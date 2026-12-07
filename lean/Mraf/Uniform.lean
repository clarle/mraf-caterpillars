import Mraf.Reduction

/-!
# The uniform multiplier used in the manuscript

The original development used `8*k+1` in its decision reduction.  This
module proves the simpler manuscript variant `t = 32*n`: its discrepancy is
at most `t/2`, and its output size is independent of the input threshold.

As in `Mraf.Reduction`, the upper caterpillar comparison is an explicit
theorem premise, not an axiom.  This file does not formalize NP-hardness.
-/

namespace Mraf

/-- The numerical discrepancy is at most half the uniform multiplier. -/
theorem uniform_half_step_arithmetic {p m n : ℕ}
    (hp : p ≤ n) (hm : m ≤ (32 * n) * p)
    (herror : ((32 * n) * p - m) ^ 2 ≤ 8 * m) :
    m ≤ (32 * n) * p ∧ (32 * n) * p ≤ m + 16 * n := by
  refine ⟨hm, ?_⟩
  have hmn : m ≤ (32 * n) * n :=
    hm.trans (Nat.mul_le_mul_left (32 * n) hp)
  have hd : (32 * n) * p - m ≤ 16 * n := by
    by_contra h
    have hlarge : 16 * n + 1 ≤ (32 * n) * p - m := by omega
    have hsq := Nat.mul_le_mul hlarge hlarge
    nlinarith [herror]
  have hsub := Nat.sub_add_cancel hm
  omega

/-- The paper's half-step interval for the concrete quartet objective. -/
theorem uniform_half_step (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) :
    quartetMraf (inflate p (32 * n)) ≤ (32 * n) * sourceOpt p ∧
      (32 * n) * sourceOpt p ≤ quartetMraf (inflate p (32 * n)) + 16 * n := by
  have hm := quartetMraf_le_sourceOpt (inflate p (32 * n))
  have hs := squared_error_of_sqrt_bound hm (hcomparison _)
  have hamp := permutation_amplification (t := 32 * n) p (by omega)
  rw [hamp] at hm hs
  exact uniform_half_step_arithmetic (sourceOpt_le_length p) hm hs

/-- A short generic ceiling argument from a half-step interval. -/
theorem uniform_rounding_arithmetic {p m n : ℕ} (hn : 0 < n)
    (hm : m ≤ (32 * n) * p)
    (hhalf : (32 * n) * p ≤ m + 16 * n) :
    p = (m + 32 * n - 1) / (32 * n) := by
  have ht : 0 < 32 * n := by omega
  have hstrict : (32 * n) * p < m + 32 * n := by omega
  apply Eq.symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm p]
    omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p]
    omega

/-- Exact optimization recovery with the uniform multiplier `32*n`. -/
theorem uniform_exact_recovery (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) :
    sourceOpt p =
      (quartetMraf (inflate p (32 * n)) + 32 * n - 1) / (32 * n) := by
  obtain ⟨hm, hhalf⟩ := uniform_half_step hcomparison p hn
  exact uniform_rounding_arithmetic hn hm hhalf

/-- Decision correctness for every natural threshold, with no `k ≤ n`
normalization hypothesis. -/
theorem uniform_reduction_correct (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) (k : ℕ) :
    sourceOpt p ≤ k ↔ quartetMraf (inflate p (32 * n)) ≤ (32 * n) * k := by
  obtain ⟨hm, hhalf⟩ := uniform_half_step hcomparison p hn
  constructor
  · intro hp
    exact hm.trans (Nat.mul_le_mul_left (32 * n) hp)
  · intro hmk
    by_contra hp
    have hkp : k + 1 ≤ sourceOpt p := by omega
    have hmul := Nat.mul_le_mul_left (32 * n) hkp
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- The explicit finite-object reduction used in the manuscript. -/
def uniformReduction (I : Instance) : Instance where
  size := I.size * ((32 * I.size) * (32 * I.size))
  permutation := inflate I.permutation (32 * I.size)
  budget := (32 * I.size) * I.budget

theorem uniformReduction_preserves_answer (hcomparison : CaterpillarComparison)
    (I : Instance) (hn : 0 < I.size) :
    PimsYes I ↔ QuartetYes (uniformReduction I) :=
  uniform_reduction_correct hcomparison I.permutation hn I.budget

/-- Exact output leaf count, independent of the supplied threshold.
This is an output-size theorem, not a formal running-time theorem. -/
theorem uniformReduction_size (I : Instance) :
    (uniformReduction I).size = 1024 * I.size ^ 3 := by
  change I.size * ((32 * I.size) * (32 * I.size)) = 1024 * I.size ^ 3
  ring

end Mraf
