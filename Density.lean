import Boundary
import Infinite

/-! Exact lower natural density statement using the rational cuts of
    1 - 1/sqrt(2). Natural arithmetic avoids all floating point constants. -/
namespace Circles

theorem radial_estimate (k M s : Nat) (hk : 0 < k) (hm : value k ≤ M)
    (big : let t := s*4; t+t+t*t*t ≤ M) :
    s * cut (D k) 0 ≤ (s+1)*M := by
  let n := D k
  let t := s*4
  have hn : 0 < n := by unfold n D; have := grows k; omega
  have hM := value_lower k
  have cmax : cut n 0 ≤ 2*M := by
    have r := cut_spec n 0 (2*M)
    have w := times_sq 2 M
    have h := mono (show k ≤ M by omega)
    unfold n D at *
    omega
  obtain ⟨hl,hu⟩ := height_spec n hn
  have tot := total n _ hl hu
  have exactA : A n = 2*value k := exact_value k
  have cn := cut_spec n 0 0
  have z : sq 0 = 0 := rfl
  have h : height n + 1 = cut n 0 := by unfold height; omega
  have eq : cut n 0 + cut n 0 = value k + value k + 1 + S (mark n) (height n) := by omega
  have agg := congrArg (fun u : Nat => u*t) eq
  dsimp only at agg
  simp only [Nat.add_mul, Nat.one_mul] at agg
  have bd := sparse n t (height n)
  have vt := Nat.mul_le_mul_right t hm
  have bt : t+t+t*t*t ≤ M := big
  have x : cut n 0 * t = s * cut n 0 * 4 := by unfold t; ac_rfl
  have y : M*t = s*M*4 := by unfold t; ac_rfl
  change s * cut n 0 ≤ (s+1)*M
  rw [Nat.succ_mul]
  omega

-- If a/b is strictly above 1/sqrt(2), then the integer slack in
-- b² < 2a² absorbs the error factor (s+1)/s with s = 3b².
theorem slack (a b s : Nat) (hs : 0 < s) (large : 3*sq b ≤ s)
    (ratio : sq b < 2*sq a) :
    sq ((s+1)*b) ≤ 2*sq (s*a) := by
  have er : (s+s+1)*sq b ≤ sq s := by
    calc
      _ ≤ (s*3)*sq b := Nat.mul_le_mul_right _ (by omega)
      _ = s*(3*sq b) := by rw [Nat.mul_assoc]
      _ ≤ s*s := Nat.mul_le_mul_left s large
  have main := Nat.mul_le_mul_left (sq s) (show sq b+1 ≤ 2*sq a by omega)
  have dist : sq (s+1) = sq s + (s+s+1) := by
    rw [sq_plus]; simp [sq, Nat.add_assoc]
  have x : sq ((s+1)*b) = sq (s+1)*sq b := times_sq _ _
  have y : sq (s*a) = sq s * sq a := times_sq _ _
  rw [x,y,dist,Nat.add_mul]
  rw [Nat.mul_add,Nat.mul_one, Nat.mul_left_comm (sq s) 2] at main
  omega

theorem limit_index (k M a b s : Nat) (hk : 0 < k) (hm : value k ≤ M)
    (hs : 0 < s) (ratio : sq ((s+1)*b) ≤ 2*sq (s*a))
    (big : let t := s*4; t+t+t*t*t ≤ M) :
    k*b ≤ a*M := by
  let c := cut (D k) 0
  have hc : 2*sq k ≤ sq c := by
    have z : sq 0 = 0 := rfl
    have h := cut_spec (D k) 0 (cut (D k) 0)
    unfold c D at *
    omega
  have h := radial_estimate k M s hk hm big
  have low : 2*sq (s*(k*b)) ≤ sq ((s*c)*b) := by
    rw [show s*(k*b) = (s*b)*k by ac_rfl, show s*c*b = (s*b)*c by ac_rfl,
      times_sq, times_sq, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hc
  have mid := mono (Nat.mul_le_mul_right b h)
  have high : sq ((s+1)*M*b) ≤ 2*sq (s*(a*M)) := by
    rw [show (s+1)*M*b = ((s+1)*b)*M by ac_rfl, ← Nat.mul_assoc s a M]
    have mul := Nat.mul_le_mul_right (sq M) ratio
    rw [Nat.mul_assoc 2] at mul
    rw [times_sq, times_sq (s*a)]
    exact mul
  have chain := Nat.le_trans low (Nat.le_trans mid high)
  apply Nat.le_of_mul_le_mul_left _ hs
  apply Nat.mul_self_le_mul_self_iff.mp
  exact Nat.le_of_mul_le_mul_left chain (by decide)

-- Every m in 1..M occurs in at least one of two lists. One list may
-- contain repeats. The pigeonhole inequality only needs a covering.
theorem cover (M B : Nat)
    (boundK : ∀ k, 0 < k → value k ≤ M → k ≤ B) :
    M ≤ (gaps M).length + B := by
  have h : ∀ m ∈ List.range' 1 M, m ∈ gaps M ++ values B := by
    intro m hm
    rw [List.mem_range'_1] at hm
    rw [List.mem_append, gaps_spec M m (by omega) (by omega), in_values]
    by_cases e : ∃ n, A n = 2*m
    · obtain ⟨k,hk,_,he⟩ := (finite_test m (by omega)).mp e
      exact .inr ⟨k,hk,boundK k hk (by omega),he⟩
    · exact .inl e
  have h' := fit (List.nodup_range' 1 (by decide)) h
  simpa only [List.length_range',List.length_append,values,List.length_map,List.length_range] using h'

def threshold (q : Nat) : Nat :=
  let t := (3*sq q)*4
  t+t+t*t*t

/-- Exact rational form of liminf |gaps(M)|/M ≥ 1 - 1/√2.
For p/q in [0,1], the strict inequality p/q < 1-1/√2 is equivalent
to q² < 2(q-p)². The threshold below works for every such rational. -/
theorem lower_density (p q : Nat) (hq : 0 < q) (hp : p ≤ q)
    (hr : sq q < 2*sq (q-p)) :
    ∀ M ≥ threshold q, p*M ≤ q*(gaps M).length := by
  intro M big
  let s := 3*sq q
  have hs : 0 < s := by unfold s; have := grows q; omega
  have rat := slack (q-p) q s hs (Nat.le_refl _) hr
  have cov := cover M ((q-p)*M / q) (fun k hk hm =>
    (Nat.le_div_iff_mul_le hq).mpr (limit_index k M (q-p) q s hk hm hs rat big))
  have u := Nat.mul_le_mul_right q cov
  rw [Nat.add_mul, Nat.mul_comm M q, Nat.mul_comm (gaps M).length q] at u
  have v := Nat.div_mul_le_self ((q-p)*M) q
  have w : (q-p)*M + p*M = q*M := by rw [← Nat.add_mul,Nat.sub_add_cancel hp]
  omega

theorem liminf_cut (p q : Nat) (hq : 0 < q) (hp : p ≤ q)
    (hr : sq q < 2*sq (q-p)) :
    ∃ N, ∀ M ≥ N, p*M ≤ q*(gaps M).length :=
  ⟨threshold q, lower_density p q hq hp hr⟩

example : ∀ M ≥ threshold 1000000, 292893*M ≤ 1000000*(gaps M).length :=
  lower_density _ _ (by decide) (by decide) (by decide +kernel)

#print axioms lower_density
#print axioms liminf_cut
end Circles
