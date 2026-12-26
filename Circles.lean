import Std
/-!
First-quadrant unit lattice squares with a vertex strictly inside and
another strictly outside the circle x²+y²=n.  See OEIS A393562 and A393700.
No external libraries. All statements below this header use natural numbers.
-/
namespace Circles

def S (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => S f i + f i

def sq (x : Nat) := x*x
theorem mono {x y : Nat} (h : x ≤ y) : sq x ≤ sq y := Nat.mul_self_le_mul_self h
theorem strict {x y : Nat} (h : x < y) : sq x < sq y := Nat.mul_self_lt_mul_self h
theorem grows (x : Nat) : x ≤ sq x := Nat.le_mul_self x

-- The nearest and farthest corners have coordinates (x,y) and (x+1,y+1).
def hit (n x y : Nat) : Nat :=
  if sq x + sq y < n ∧ n < sq (x+1) + sq (y+1) then 1 else 0

theorem bound {n x y : Nat} (h : hit n x y ≠ 0) : x < n ∧ y < n := by
  have hx := grows x
  have hy := grows y
  unfold hit at h
  split at h <;> omega

theorem symm (n x y : Nat) : hit n x y = hit n y x := by
  unfold hit
  rw [Nat.add_comm (sq x), Nat.add_comm (sq (x+1))]

def A (n : Nat) := S (fun y => S (fun x => hit n x y) n) n

-- Sum just the cells with x>y, then add the diagonal separately.
def half (n y x : Nat) := if y < x then hit n x y else 0
def diag (n y x : Nat) := if x = y then hit n y y else 0

theorem addS (f g : Nat → Nat) (b : Nat) :
    S (fun i => f i + g i) b = S f b + S g b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [S, ih]; omega

theorem sumCong {f g : Nat → Nat} {b : Nat} (h : ∀ i < b, f i = g i) :
    S f b = S g b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [S, S, ih (fun i hi => h i (by omega)), h b (by omega)]

theorem zeroS (b : Nat) : S (fun _ => 0) b = 0 := by
  induction b <;> simp_all [S]

theorem transpose (f : Nat → Nat → Nat) (b c : Nat) :
    S (fun y => S (fun x => f y x) b) c = S (fun x => S (fun y => f y x) c) b := by
  induction c with
  | zero => simp only [S, zeroS]
  | succ c ih => simp only [S, ih]; exact (addS _ _ _).symm

theorem diag_row (n y b : Nat) :
    S (diag n y) b = if y < b then hit n y y else 0 := by
  induction b with
  | zero => simp [S]
  | succ b ih =>
    rw [S, ih]
    unfold diag
    split <;> split <;> split <;> omega

theorem decompose (n : Nat) :
    A n = 2 * S (fun y => S (half n y) n) n + S (fun y => hit n y y) n := by
  have h (y x : Nat) : hit n x y = half n y x + half n x y + diag n y x := by
    unfold half diag
    rcases Nat.lt_trichotomy x y with s|s|s
    · simp [s, Nat.not_lt.mpr (Nat.le_of_lt s), Nat.ne_of_lt s, symm n x y]
    · simp [s]
    · simp [s, Nat.not_lt.mpr (Nat.le_of_lt s), Nat.ne_of_gt s]
  have hrow (y : Nat) (hy : y < n) : S (fun x => hit n x y) n =
      S (half n y) n + S (fun x => half n x y) n + hit n y y := by
    rw [sumCong (f := fun x => hit n x y) (g := fun x => half n y x + half n x y + diag n y x)
      (b := n) (fun i _ => h y i), addS, addS, diag_row, if_pos hy]
  unfold A
  rw [sumCong hrow, addS, addS]
  have hf := transpose (half n) n n
  rw [← hf, Nat.two_mul]

-- For n>0 the diagonal contributes zero exactly at n=2*k^2.
def D (k : Nat) := 2 * sq k

theorem step (k : Nat) : D k < D (k+1) := by
  have hh : sq k < sq (k+1) := strict (Nat.lt_succ_self k)
  unfold D
  omega

theorem diagonal (n b : Nat) (hn : 0 < n) :
    (S (fun y => hit n y y) b = 0 ∧ (n ≥ D b ∨ ∃ k, 0 < k ∧ k < b ∧ n = D k)) ∨
    (S (fun y => hit n y y) b = 1 ∧ n < D b) := by
  induction b with
  | zero => exact Or.inl ⟨rfl, Or.inl (Nat.zero_le _)⟩
  | succ b ih =>
    rw [S]
    have st := step b
    have hh : hit n b b = if D b < n ∧ n < D (b+1) then 1 else 0 := by
      simp only [hit, D, Nat.two_mul]
    rw [hh]
    rcases ih with ⟨z, hb | ⟨k, hk, hkb, he⟩⟩ | ⟨one,lt⟩
    · by_cases h : n = D b
      · left
        have : b ≠ 0 := by intro hz; subst b; simp [D, sq] at h; omega
        refine ⟨?_, Or.inr ⟨b, by omega, by omega, h⟩⟩
        split <;> omega
      · by_cases h' : n < D (b+1)
        · right; split <;> omega
        · left; exact ⟨by split <;> omega, Or.inl (by omega)⟩
    · have hlt : D k < D b := Nat.mul_lt_mul_of_pos_left (strict hkb) (by decide)
      left; exact ⟨by split <;> omega, Or.inr ⟨k,hk,by omega,he⟩⟩
    · right; split <;> omega

theorem noDiag (k : Nat) : S (fun y => hit (D k) y y) (D k) = 0 := by
  rw [← zeroS (D k)]
  apply sumCong
  intro y _
  change hit (D k) y y = 0
  unfold hit D
  rcases Nat.lt_or_ge y k with h|h
  · have := mono (show y+1 ≤ k from h); split <;> omega
  · have := mono h; split <;> omega

theorem even_form {n m : Nat} (hn : n > 0) (h : A n = 2*m) :
    ∃ k, 0 < k ∧ n = D k := by
  have s := decompose n
  have gg := grows n
  rcases diagonal n n hn with ⟨_, hr | ⟨k,hk,_,he⟩⟩ | ⟨_,_⟩
  · unfold D at hr; omega
  · exact ⟨k,hk,he⟩
  · omega

-- Binary search for the least x such that x²+y² ≥ n.
def search (n y : Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel+1, a, b =>
    if a < b then
      let mid := (a+b)/2
      if sq mid + sq y < n then search n y fuel (mid+1) b
      else search n y fuel a mid
    else a

def cut (n y : Nat) := search n y n 0 n

theorem search_spec (n y fuel a b : Nat) (width : b ≤ a+fuel)
    (lo : ∀ x < a, sq x + sq y < n) (hi : n ≤ sq b + sq y) (x : Nat) :
    x < search n y fuel a b ↔ sq x + sq y < n := by
  induction fuel generalizing a b with
  | zero =>
    rw [search]
    refine ⟨lo x, fun lt => ?_⟩
    by_cases h : x < a
    · exact h
    · have := mono (show b ≤ x by omega); omega
  | succ f ih =>
    rw [search]
    split
    · dsimp only
      split
      · apply ih _ _ (by omega) _ hi
        intro t ht
        have := mono (show t ≤ (a+b)/2 by omega)
        omega
      · exact ih _ _ (by omega) lo (by omega)
    · refine ⟨lo x, fun lt => ?_⟩
      by_cases h : x < a
      · exact h
      · have := mono (show b ≤ x by omega); omega

theorem cut_spec (n y x : Nat) : x < cut n y ↔ sq x + sq y < n :=
  search_spec _ _ _ _ _ (by omega) (by intros; omega) (by have := grows n; omega) x

theorem cut_le (n y : Nat) : cut n y ≤ n := by
  have := cut_spec n y n
  have := grows n
  omega

def lower (n y : Nat) := max (y+1) (cut (n+1) (y+1) - 1)
def row (n y : Nat) := cut n y - lower n y

theorem block (a b w : Nat) :
    S (fun x => if a ≤ x ∧ x < b then 1 else 0) w = min w b - a := by
  induction w with
  | zero => simp [S]
  | succ w ih =>
    rw [S, ih]
    split <;> omega

theorem row_sum (n y : Nat) : S (half n y) n = row n y := by
  have h (x : Nat) : half n y x =
      if lower n y ≤ x ∧ x < cut n y then 1 else 0 := by
    have := cut_spec (n+1) (y+1) (x+1)
    have := cut_spec n y x
    unfold half hit lower
    split <;> split <;> try split
    all_goals omega
  rw [sumCong (g := fun x => if lower n y ≤ x ∧ x < cut n y then 1 else 0)
    (fun i _ => h i), block, Nat.min_eq_right (cut_le n y)]
  rfl

theorem row_pos (k y : Nat) (hy : y < k) : 1 ≤ row (D k) y := by
  have g := strict hy
  have u : k < cut (D k) y := (cut_spec _ _ _).mpr (by unfold D; omega)
  have sy : sq y < sq (y+1) := strict (Nat.lt_succ_self y)
  have cs := cut_spec (D k) y (cut (D k) y)
  have cn := cut_spec (D k+1) (y+1) (cut (D k) y)
  unfold row lower
  omega

theorem row_zero (k y : Nat) (hy : k ≤ y) : row (D k) y = 0 := by
  have g := mono hy
  have h := cut_spec (D k) y y
  unfold D at h
  unfold row lower D
  omega

theorem truncS (f : Nat → Nat) (k b : Nat) (hk : k ≤ b) (h : ∀ i, k ≤ i → f i = 0) :
    S f b = S f k := by
  induction b with
  | zero => have : k = 0 := (by omega); subst k; rfl
  | succ b ih =>
    by_cases h' : k ≤ b
    · rw [S, h b h', Nat.add_zero, ih h']
    · have : k = b+1 := (by omega); subst k; rfl

def value (k : Nat) := S (row (D k)) k

theorem exact_value (k : Nat) : A (D k) = 2 * value k := by
  rw [decompose, noDiag, Nat.add_zero]
  have : k ≤ D k := by unfold D; have := grows k; omega
  rw [sumCong (g := row (D k)) (b := D k) (fun y _ => row_sum (D k) y),
    truncS _ k _ this (row_zero k)]
  rfl

theorem value_lower (k : Nat) : k ≤ value k := by
  suffices h : ∀ b ≤ k, b ≤ S (row (D k)) b from h k (Nat.le_refl _)
  intro b hb
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    rw [S]; have := ih (by omega); have := row_pos k b (by omega); omega

theorem circle_bound (k : Nat) : 2*k ≤ A (2*(k*k)) := by
  change 2*k ≤ A (D k)
  rw [exact_value]
  exact Nat.mul_le_mul_left _ (value_lower k)

theorem finite_test (m : Nat) (hm : 0 < m) :
    (∃ n, A n = 2*m) ↔ ∃ k, 0 < k ∧ k ≤ m ∧ value k = m := by
  constructor
  · rintro ⟨n, hn⟩
    have pos : 0 < n := by
      by_cases h : n = 0
      · subst n; have h0 : A 0 = 0 := rfl; omega
      · omega
    obtain ⟨k,hk,rfl⟩ := even_form pos hn
    rw [exact_value] at hn
    have := value_lower k
    exact ⟨k, hk, by omega, by omega⟩
  · rintro ⟨k, _, _, hv⟩
    exact ⟨D k, by rw [exact_value, hv]⟩

#print axioms circle_bound
#print axioms finite_test

def values (b : Nat) := (List.range b).map (fun i => value (i+1))
def gaps (b : Nat) : List Nat :=
  let reached := values b
  ((List.range b).map Nat.succ).filter (fun m => decide (m ∉ reached))

theorem in_values (b m : Nat) :
    m ∈ values b ↔ ∃ k, 0 < k ∧ k ≤ b ∧ value k = m := by
  simp only [values, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,he⟩; exact ⟨i+1, by omega, by omega,he⟩
  · rintro ⟨k,hk,hle,he⟩; cases k with
    | zero => omega
    | succ i => exact ⟨i, by omega, he⟩

theorem gaps_spec (b m : Nat) (hm : 0 < m) (hb : m ≤ b) :
    m ∈ gaps b ↔ ¬ ∃ n, A n = 2*m := by
  have hm' : m ∈ (List.range b).map Nat.succ := by
    simp only [List.mem_map,List.mem_range]
    exact ⟨m-1, by omega, by omega⟩
  simp only [gaps, List.mem_filter, hm', true_and, decide_eq_true_eq,
    in_values, finite_test m hm]
  apply not_congr
  constructor
  · rintro ⟨k,hk,_,h⟩; have := value_lower k; exact ⟨k,hk,by omega,h⟩
  · rintro ⟨k,hk,hkm,h⟩; exact ⟨k,hk,by omega,h⟩

theorem six_missing : ¬ ∃ n, A n = 6 :=
  (gaps_spec 3 3 (by decide) (by decide)).mp (by decide +kernel)
#print axioms gaps_spec
#print axioms six_missing
end Circles
