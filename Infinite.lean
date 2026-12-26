import Odd

/- Infinitely many even omissions. The proof uses the last half of the
   rows and the fact that consecutive heights cannot both contain a boundary
   point at radius squared 2k². No asymptotic density formula is assumed. -/
namespace Circles

theorem sq_parity (x : Nat) : sq x % 2 = x % 2 := by
  unfold sq
  rw [Nat.mul_mod]
  have h : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

theorem off_boundary (k x y : Nat) (he : sq x + sq y = D k) :
    y % 2 = k % 2 := by
  have := square_mod x
  have := square_mod y
  have := square_mod k
  have := sq_parity y
  have := sq_parity k
  unfold D at he
  omega

theorem drop_row (k y : Nat) (hy : y < k) :
    cut (D k) y + (if (y+1)%2 = k%2 then 0 else 1) ≤
    row (D k) y + cut (D k) (y+1) := by
  let n := D k
  let u := cut n (y+1)
  have h : k ≤ u := by
    by_cases hk : k = 0
    · omega
    have := strict (show k-1 < k by omega)
    have := mono (show y+1 ≤ k by omega)
    have r := cut_spec (D k) (y+1) (k-1)
    unfold D at r
    unfold u n D
    omega
  have hcut := cut_spec n (y+1) u
  have hnext := cut_spec (n+1) (y+1) u
  have hs := cut_spec (n+1) (y+1) (u+1)
  have hg : sq u < sq (u+1) := strict (Nat.lt_succ_self u)
  change cut n y + _ ≤ row n y + u
  unfold row lower
  have ge : n ≤ sq u + sq (y+1) := by
    have hx : ¬ u < cut n (y+1) := Nat.lt_irrefl u
    omega
  split
  · omega
  · rename_i bad
    have ne : sq u + sq (y+1) ≠ n := fun e => bad (off_boundary _ _ _ e)
    have : y+1 < k := by omega
    omega

theorem tail (k s d : Nat) (hk : s+d ≤ k) :
    2*(S (row (D k)) s + cut (D k) s) + d ≤
    2*(S (row (D k)) (s+d) + cut (D k) (s+d)) + 1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp
    | 1 =>
      have a := drop_row k s (by omega)
      rw [S]; omega
    | d+2 =>
      have a := drop_row k (s+d) (by omega)
      have b := drop_row k (s+d+1) (by omega)
      have c := ih d (by omega) (by omega)
      rw [show s+(d+2) = s+d+1+1 by omega, S, S]
      split at a <;> split at b <;> omega

theorem times_sq (c k : Nat) : sq (c*k) = (c*c)*sq k :=
  Nat.mul_mul_mul_comm _ _ _ _

theorem growth (k : Nat) : 21*k ≤ 20*value k + 15 := by
  let s := k/2
  have h : s ≤ k := by unfold s; omega
  have hs : 4 * sq s ≤ sq k := by
    have hh := mono (show 2*s ≤ k by unfold s; omega)
    rw [times_sq] at hh; omega
  have hq : D k ≤ sq (cut (D k) s) + sq s := by
    have := cut_spec (D k) s (cut (D k) s)
    omega
  have hr : 13*k ≤ 10*cut (D k) s := by
    apply Nat.mul_self_le_mul_self_iff.mp
    change sq (13*k) ≤ sq (10*cut (D k) s)
    rw [times_sq, times_sq]
    unfold D at *
    omega
  have hf : cut (D k) k ≤ k := by
    have := cut_spec (D k) k k
    unfold D at *
    omega
  have hi : ∀ b ≤ k, b ≤ S (row (D k)) b := by
    intro b hb
    induction b with
    | zero => exact Nat.zero_le _
    | succ b ih =>
      rw [S]; have := ih (by omega); have := row_pos k b (by omega); omega
  have hpre := hi s h
  have hh := tail k s (k-s) (by omega)
  rw [Nat.add_sub_of_le h] at hh
  have : 2*s ≤ k := by unfold s; omega
  unfold value
  omega

theorem fit {xs ys : List Nat} (nd : xs.Nodup) (h : ∀ a ∈ xs, a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := h a (by simp)
    obtain ⟨na,nd'⟩ := List.nodup_cons.mp nd
    have aux : ∀ b ∈ xs, b ∈ ys.erase a := by
      intro b hb
      have ne : b ≠ a := by intro e; subst b; contradiction
      rw [List.mem_erase_of_ne ne]
      exact h b (by simp [hb])
    have hc := ih nd' aux
    rw [List.length_erase_of_mem ha] at hc
    have hn : ys.length > 0 := by cases ys <;> simp_all
    rw [List.length_cons]; omega

theorem arbitrarily_large_missing (b : Nat) :
    ∃ m, b < m ∧ m ≤ 21*(b+1) ∧ ¬ ∃ n, A n = 2*m := by
  apply Classical.byContradiction
  intro contra
  let B := 20*(b+1)
  have incl : ∀ m ∈ List.range' (b+1) (B+1), m ∈ values B := by
    intro m hm
    rw [List.mem_range'_1] at hm
    have hh : m ≤ 21*(b+1) := by unfold B at hm; omega
    have got : ∃ n, A n = 2*m := Classical.byContradiction
      (fun hn => contra ⟨m,by omega,hh,hn⟩)
    obtain ⟨k,hk,_,he⟩ := (finite_test m (by omega)).mp got
    have := growth k
    exact (in_values B m).mpr ⟨k,hk,by unfold B; omega,he⟩
  have bad := fit (List.nodup_range' 1 (by decide)) incl
  simp [values] at bad; omega

#print axioms growth
#print axioms arbitrarily_large_missing
end Circles
