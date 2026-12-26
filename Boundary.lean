import First
/-! A uniform sublinear estimate for the positive lattice points on a circle.
We count short chords by their displacement, without any results on divisors. -/
namespace Circles

theorem cross {n i j : Nat} (ei : edge n i) (ej : edge n j) (lt : i < j) :
    cut n (j+1) < cut n (i+1) := by
  have hs := strict (show i+1 < j+1 by omega)
  unfold edge at *
  exact Nat.mul_self_lt_mul_self_iff.mp
    (show sq (cut n (j+1)) < sq (cut n (i+1)) by omega)

theorem sq_plus (x y : Nat) : sq (x+y) = sq x + (x*y+x*y) + sq y := by
  simp only [sq,Nat.mul_add,Nat.add_mul,Nat.mul_comm y x]
  omega

-- A chord ending at (cut n (i+1),i+1), starting a units to the right
-- and b units below it.  b is strictly positive.
def chord (n i a b : Nat) : Prop :=
  edge n i ∧ ∃ j, edge n j ∧ j < i ∧ j+b = i ∧ cut n (i+1)+a = cut n (j+1)

theorem chord_eq {n i j a b : Nat} (endPt : edge n i) (startPt : edge n j)
    (dy : j+b = i) (dx : cut n (i+1)+a = cut n (j+1)) :
    cut n (i+1)*a + cut n (i+1)*a + sq a =
    (j+1)*b + (j+1)*b + sq b := by
  have h := sq_plus (cut n (i+1)) a
  rw [dx] at h
  have v := sq_plus (j+1) b
  rw [show j+1+b = i+1 by omega] at v
  unfold edge at *
  omega

theorem distinct {n i u a b : Nat} (hi : chord n i a b) (hu : chord n u a b)
    (lt : i < u) : False := by
  obtain ⟨ei,j,ej,hji,dy,dx⟩ := hi
  obtain ⟨eu,v,ev,_,dy',dx'⟩ := hu
  have e1 := chord_eq ei ej dy dx
  have e2 := chord_eq eu ev dy' dx'
  have h1 := Nat.mul_le_mul_right a (Nat.le_of_lt (cross ei eu lt))
  have h2 := Nat.mul_lt_mul_of_pos_right (show j+1 < v+1 by omega) (show 0 < b by omega)
  omega

open Classical in
noncomputable def count (p : Prop) : Nat := if p then 1 else 0

theorem count_true {p : Prop} (h : p) : count p = 1 := by simp [count,h]
theorem count_false {p : Prop} (h : ¬p) : count p = 0 := by simp [count,h]

theorem below (f : Nat → Nat) {i h : Nat} (lt : i < h) : f i ≤ S f h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [S]
    by_cases e : i = h
    · subst i; omega
    · have := ih (by omega); omega

theorem sum_le {f g : Nat → Nat} (h : Nat) (p : ∀ i < h, f i ≤ g i) : S f h ≤ S g h := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    rw [S, S]
    exact Nat.add_le_add (ih (fun i hi => p _ (by omega))) (p h (by omega))

theorem const_sum (x h : Nat) : S (fun _ => x) h = x*h := by
  induction h with
  | zero => simp [S]
  | succ h ih => rw [S, ih, Nat.mul_succ]

theorem one_chord (n a b h : Nat) :
    S (fun i => count (chord n i a b)) h ≤ 1 := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    rw [S]
    by_cases e : chord n h a b
    · have hh (i : Nat) (lt : i < h) : count (chord n i a b) = 0 :=
        count_false (fun p => distinct p e lt)
      rw [sumCong (g := fun _ => 0) (b := h) hh, zeroS, count_true e]; decide
    · rw [count_false e]; omega

noncomputable def short (n t i : Nat) :=
  S (fun a => S (fun b => count (chord n i a b)) t) t

theorem short_bound (n t h : Nat) : S (short n t) h ≤ t*t := by
  unfold short
  rw [transpose (fun i a => S (fun b => count (chord n i a b)) t) t h]
  apply Nat.le_trans _ (Nat.le_of_eq (const_sum t t))
  apply sum_le
  intro a _
  rw [transpose (fun i b => count (chord n i a b)) t h]
  have h1 : S (fun _ => 1) t = t := by rw [const_sum,Nat.one_mul]
  exact Nat.le_trans (sum_le _ (fun b _ => one_chord n a b h)) (Nat.le_of_eq h1)

-- A separated endpoint has no earlier endpoint within distance t in both coordinates.
def separated (n t i : Nat) := edge n i ∧
  ∀ j, j < i → edge n j → t ≤ i-j ∨ t ≤ cut n (j+1) - cut n (i+1)

noncomputable def long (n t i : Nat) := count (separated n t i)

theorem split_mark (n t i : Nat) : mark n i ≤ long n t i + short n t i := by
  by_cases e : edge n i
  · have he : mark n i = 1 := by unfold edge at e; unfold mark; rw [if_pos e]
    rw [he]
    by_cases sep : separated n t i
    · unfold long; rw [count_true sep]; omega
    · have bad : ∃ j, j < i ∧ edge n j ∧ i-j < t ∧ cut n (j+1)-cut n (i+1) < t := by
        apply Classical.byContradiction
        intro hc
        apply sep
        refine ⟨e,fun j lt ej => ?_⟩
        by_cases bs : t ≤ i-j
        · exact Or.inl bs
        · exact Or.inr (Nat.le_of_not_lt (fun r => hc ⟨j,lt,ej,by omega,r⟩))
      obtain ⟨j,lt,ej,bd,ad⟩ := bad
      have := cross ej e lt
      let a := cut n (j+1) - cut n (i+1)
      have c : chord n i a (i-j) := ⟨e,j,ej,lt,by omega,by unfold a; omega⟩
      have h1 := below (fun b => count (chord n i a b)) bd
      dsimp only at h1; rw [count_true c] at h1
      have h2 := below (fun u => S (fun b => count (chord n i u b)) t) ad
      exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_add_left _ _)
  · unfold edge at e; unfold mark; rw [if_neg e]; omega

theorem start_max (n i : Nat) : cut n (i+1) ≤ cut n 0 := by
  have := cut_spec n (i+1) (cut n 0)
  have := cut_spec n 0 (cut n 0)
  have z : sq 0 = 0 := rfl
  omega

-- Bound the number of separated endpoints in a prefix by the last one's coordinate budget.
theorem packed (n t h : Nat) :
    S (long n t) h = 0 ∨ ∃ i, i < h ∧ separated n t i ∧
    S (long n t) h * t + cut n (i+1) ≤ t + i + cut n 0 := by
  induction h with
  | zero => exact .inl rfl
  | succ h ih =>
    by_cases e : separated n t h
    · right
      refine ⟨h, Nat.lt_succ_self _, e, ?_⟩
      have he : long n t h = 1 := count_true e
      rw [S,he,Nat.succ_mul]
      rcases ih with z|⟨i,lt,ei,bd⟩
      · rw [z,Nat.zero_mul]; have := start_max n h; omega
      · have := cross ei.1 e.1 lt
        rcases e.2 i lt ei.1 with r|r <;> omega
    · have he : long n t h = 0 := count_false e
      rw [S,he,Nat.add_zero]
      rcases ih with z|⟨i,lt,ei,bd⟩
      · exact .inl z
      · exact .inr ⟨i,by omega,ei,bd⟩

theorem sparse (n t h : Nat) :
    S (mark n) h * t ≤ t + h + cut n 0 + t*t*t := by
  have hs := sum_le (f := mark n) (g := fun i => long n t i + short n t i)
    h (fun i _ => split_mark n t i)
  rw [addS] at hs
  have u := Nat.mul_le_mul_right t hs
  rw [Nat.add_mul] at u
  have v := Nat.mul_le_mul_right t (short_bound n t h)
  rcases packed n t h with z|⟨i,lt,_,bd⟩
  · rw [z,Nat.zero_mul] at u; omega
  · omega

#print axioms sparse
end Circles
