import Odd

/-! Counting by horizontal strips, with the correction for strict boundary
    conditions. The final theorem is the least-index formula for A393699. -/
namespace Circles

def edge (n i : Nat) := sq (cut n (i+1)) + sq (i+1) = n

def mark (n i : Nat) : Nat :=
  if sq (cut n (i+1)) + sq (i+1) = n then 1 else 0

theorem edge_iff (n i : Nat) : edge n i ↔ ∃ x, sq x + sq (i+1) = n := by
  constructor
  · exact fun he => ⟨_,he⟩
  · rintro ⟨x,hx⟩
    have h1 := cut_spec n (i+1) x
    have h2 := cut_spec n (i+1) (cut n (i+1))
    have le : cut n (i+1) ≤ x := by omega
    have := mono le
    unfold edge
    omega

theorem row_identity (n i : Nat) (hi : sq (i+1) < n) :
    S (fun x => hit n x i) n + cut n (i+1) + mark n i = cut n i + 1 := by
  rw [full_row]
  have ht := along n i
  have zero : sq 0 = 0 := rfl
  have h0 := cut_spec n (i+1) 0
  have h1 := cut_spec n (i+1) (cut n (i+1))
  have h2 := cut_spec (n+1) (i+1) (cut n (i+1))
  have h3 := cut_spec n (i+1) (cut (n+1) (i+1))
  have h4 := cut_spec (n+1) (i+1) (cut (n+1) (i+1))
  have h5 := cut_spec (n+1) (i+1) (cut n (i+1)+1)
  have h6 : sq (cut n (i+1)) < sq (cut n (i+1)+1) := strict (Nat.lt_succ_self _)
  unfold mark
  split <;> omega

theorem strip (n h : Nat) (lo : sq h < n) :
    S (fun y => S (fun x => hit n x y) n) h + cut n h + S (mark n) h =
    cut n 0 + h := by
  induction h with
  | zero => simp [S]
  | succ i ih =>
    have hl : sq i < sq (i+1) := strict (Nat.lt_succ_self _)
    have hl' : sq (i+1) < n := lo
    have := ih (by omega)
    have := row_identity n i hl'
    simp only [S]
    omega

theorem total (n h : Nat) (lo : sq h < n) (hi : n ≤ sq (h+1)) :
    A n + S (mark n) h = 2*h+1 := by
  have := grows h
  have hz (y : Nat) (hy : h+1 ≤ y) : S (fun x => hit n x y) n = 0 := by
    rw [full_row]; have := cut_spec n y 0; have := mono hy; omega
  unfold A
  rw [truncS _ (h+1) n (by omega) hz, S, full_row]
  have t := strip n h lo
  have zero : sq 0 = 0 := rfl
  have one : sq 1 = 1 := rfl
  have := cut_spec n 0 h
  have := cut_spec n 0 (h+1)
  have := cut_spec (n+1) (h+1) 1
  omega

def height (n : Nat) := cut n 0 - 1

theorem height_spec (n : Nat) (hn : 0 < n) :
    sq (height n) < n ∧ n ≤ sq (height n + 1) := by
  have z : sq 0 = 0 := rfl
  have := cut_spec n 0 0
  have := cut_spec n 0 (height n)
  have := cut_spec n 0 (height n+1)
  unfold height at *
  omega

theorem mark_zero (n h : Nat) : S (mark n) h = 0 ↔ ∀ i < h, ¬ edge n i := by
  induction h with
  | zero => simp [S]
  | succ i ih =>
    rw [S, Nat.add_eq_zero_iff, ih]
    have hm : mark n i = 0 ↔ ¬edge n i := by
      unfold mark edge
      split <;> simp_all
    rw [hm]
    constructor
    · rintro ⟨h1,h2⟩ j hj
      by_cases e : j = i
      · exact e ▸ h2
      · exact h1 j (by omega)
    · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩

def Represented (n : Nat) := ∃ x y : Nat, 0 < x ∧ 0 < y ∧ sq x + sq y = n

theorem max_iff (n h : Nat) (lo : sq h < n) (hi : n ≤ sq (h+1)) :
    A n = 2*h+1 ↔ ¬ Represented n := by
  have z : sq 0 = 0 := rfl
  have t := total n h lo hi
  rw [show A n = 2*h+1 ↔ S (mark n) h = 0 by omega, mark_zero]
  constructor
  · rintro he ⟨x,y,hx,hy,eq⟩
    have := grows x
    have hlt : y < h+1 := Nat.mul_self_lt_mul_self_iff.mp (show sq y < sq (h+1) by omega)
    exact he (y-1) (by omega) ((edge_iff _ _).mpr ⟨x,by rw [Nat.sub_add_cancel hy, eq]⟩)
  · intro hr i lt e
    obtain ⟨x,hx⟩ := (edge_iff _ _).mp e
    have := mono (show i+1 ≤ h by omega)
    have xp : 0 < x := by
      by_cases xz : x = 0
      · rw [xz,z] at hx; omega
      · omega
    exact hr ⟨x,i+1,xp,by omega,hx⟩

theorem before (m n : Nat) (hn : n ≤ sq m) : A n < 2*m+1 := by
  by_cases h0 : n = 0
  · subst n; have : A 0 = 0 := rfl; omega
  obtain ⟨lo,hi⟩ := height_spec n (by omega)
  have := total n _ lo hi
  have : height n < m := Nat.mul_self_lt_mul_self_iff.mp (show sq (height n) < sq m by omega)
  omega

open Classical in
noncomputable def first (m : Nat) : Nat :=
  if m = 0 then 1 else if Represented (sq m+2) then sq m+3 else sq m+2

theorem first_index (m : Nat) :
    A (first m) = 2*m+1 ∧ ∀ n < first m, A n ≠ 2*m+1 := by
  by_cases hz : m = 0
  · subst m
    rw [first, if_pos rfl]
    exact ⟨by decide +kernel,fun n hn => by have : n = 0 := (by omega); subst n; decide⟩
  have step' : sq (m+1) = sq m + m + m + 1 := by
    simp only [sq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_assoc]
  have one : Represented (sq m+1) := ⟨m,1,by omega,by decide,rfl⟩
  have bad : A (sq m+1) ≠ 2*m+1 := fun h => (max_iff _ _ (by omega) (by omega)).mp h one
  have two := max_iff (sq m+2) m (by omega) (by omega)
  have early (n : Nat) (hn : n ≤ sq m + 1) : A n ≠ 2*m+1 := by
    by_cases e : n = sq m+1
    · exact e ▸ bad
    · exact Nat.ne_of_lt (before _ _ (by omega))
  unfold first
  rw [if_neg hz]
  split
  · rename_i rep
    have bad2 : A (sq m+2) ≠ 2*m+1 := fun h => two.mp h rep
    have r : (sq m+3)%4 = 3 := by
      obtain ⟨x,y,_,_,eq⟩ := rep
      have := square_mod x
      have := square_mod y
      have := square_mod m
      omega
    refine ⟨three_mod _ _ (by omega) (by omega) r, ?_⟩
    intro n hn
    by_cases e : n = sq m+2
    · exact e ▸ bad2
    · exact early _ (by omega)
  · rename_i no
    exact ⟨two.mpr no, fun n hn => early n (by omega)⟩

-- An executable version of the same first index. The boundary count at m²+2
-- is evaluated in m rows. Each row uses binary search.
def firstExec (m : Nat) : Nat :=
  if m = 0 then 1 else if S (mark (sq m+2)) m = 0 then sq m+2 else sq m+3

theorem firstExec_eq (m : Nat) : firstExec m = first m := by
  by_cases hz : m = 0
  · simp [firstExec,first,hz]
  have step' : sq (m+1) = sq m + m + m + 1 := by
    simp only [sq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_assoc]
  have h := max_iff (sq m+2) m (by omega) (by omega)
  have t := total (sq m+2) m (by omega) (by omega)
  unfold firstExec first
  rw [if_neg hz, if_neg hz]
  by_cases rep : Represented (sq m+2)
  · have ne : A (sq m+2) ≠ 2*m+1 := fun e => h.mp e rep
    rw [if_pos rep, if_neg (show S (mark (sq m+2)) m ≠ 0 by omega)]
  · have := h.mpr rep
    rw [if_neg rep, if_pos (show S (mark (sq m+2)) m = 0 by omega)]

#print axioms firstExec_eq
#print axioms total
#print axioms first_index
end Circles
