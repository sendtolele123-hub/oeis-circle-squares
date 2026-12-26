import Circles

/- Every odd number greater than one is attained at two distinct indices.
   Uses only the geometric counting function from Circles. -/
namespace Circles

theorem full_row (n y : Nat) :
    S (fun x => hit n x y) n = cut n y - (cut (n+1) (y+1) - 1) := by
  have h (x : Nat) : hit n x y =
      if cut (n+1) (y+1)-1 ≤ x ∧ x < cut n y then 1 else 0 := by
    have := cut_spec (n+1) (y+1) (x+1)
    have := cut_spec n y x
    unfold hit
    split <;> split <;> omega
  rw [sumCong (g := fun x => if cut (n+1) (y+1)-1 ≤ x ∧ x < cut n y then 1 else 0)
    (fun i _ => h i), block, Nat.min_eq_right (cut_le n y)]

theorem along (n y : Nat) : cut (n+1) (y+1) ≤ cut n y := by
  have s : sq y < sq (y+1) := strict (Nat.lt_succ_self y)
  have := cut_spec n y (cut n y)
  have := cut_spec (n+1) (y+1) (cut n y)
  omega

theorem telescope (n m : Nat) (lo : sq m < n)
    (free : ∀ x y, sq x + sq y ≠ n) :
    S (fun y => S (fun x => hit n x y) n) m + cut n m = cut n 0 + m := by
  induction m with
  | zero => simp [S]
  | succ m ih =>
    rw [S, full_row]
    have hs : sq m < sq (m+1) := strict (Nat.lt_succ_self m)
    have ih' := ih (by omega)
    have h1 := along n m
    have nz := cut_spec n (m+1) 0
    have zero : sq 0 = 0 := rfl
    have a := cut_spec n (m+1) (cut n (m+1))
    have b := cut_spec (n+1) (m+1) (cut n (m+1))
    have c := cut_spec n (m+1) (cut (n+1) (m+1))
    have d := cut_spec (n+1) (m+1) (cut (n+1) (m+1))
    have ne := free (cut n (m+1)) (m+1)
    omega

theorem plain (n m : Nat) (lo : sq m < n) (hi : n ≤ sq (m+1))
    (free : ∀ x y, sq x + sq y ≠ n) : A n = 2*m+1 := by
  have hm := grows m
  have hz (y : Nat) (hy : m+1 ≤ y) : S (fun x => hit n x y) n = 0 := by
    rw [full_row]; have := cut_spec n y 0; have := mono hy; omega
  unfold A
  rw [truncS _ (m+1) n (by omega) hz, S, full_row]
  have t := telescope n m lo free
  have zero : sq 0 = 0 := rfl
  have := cut_spec n 0 m
  have := cut_spec n 0 (m+1)
  have := cut_spec (n+1) (m+1) 1
  have one : sq 1 = 1 := rfl
  omega

theorem square_mod (x : Nat) : sq x % 4 = 0 ∨ sq x % 4 = 1 := by
  unfold sq
  rw [Nat.mul_mod]
  have h : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

theorem three_mod (n m : Nat) (lo : sq m < n) (hi : n ≤ sq (m+1))
    (hm : n%4 = 3) : A n = 2*m+1 := by
  apply plain n m lo hi
  intro x y
  have := square_mod x
  have := square_mod y
  omega

theorem odd_twice (m : Nat) (hm : 0 < m) :
    ∃ a b : Nat, a < b ∧ A a = 2*m+1 ∧ A b = 2*m+1 := by
  by_cases h : m ≤ 2
  · have : m = 1 ∨ m = 2 := by omega
    rcases this with h|h
    · subst m; exact ⟨3,4,by decide +kernel⟩
    · subst m; exact ⟨6,7,by decide +kernel⟩
  · have step' : sq (m+1) = sq m + m + m + 1 := by
      simp only [sq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_assoc]
    rcases square_mod m with r|r
    · refine ⟨sq m+3,sq m+7,by omega,?_,?_⟩ <;> apply three_mod <;> omega
    · refine ⟨sq m+2,sq m+6,by omega,?_,?_⟩ <;> apply three_mod <;> omega

#print axioms odd_twice
end Circles
