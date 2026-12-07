import Mathlib

/-!
# Arithmetic of the MRAF caterpillar gap reduction

This file proves only arithmetic. The parameters `p` and `m` are arbitrary
natural numbers. Instantiating them with permutation and caterpillar optima
requires separately proved combinatorial comparison and amplification lemmas.

The squared comparison used below is the exact integer form of
`t * p ≤ m + 2 * sqrt (2 * m)` when `m ≤ t * p`.
-/

namespace Mraf

/-- Converts the real square-root comparison from the MRAF paper into the
integer inequality used by this file. This does not assert that particular
tree or permutation optima satisfy that comparison. -/
theorem squared_error_of_sqrt_bound {q m : ℕ} (hmq : m ≤ q)
    (hbound : (q : ℝ) ≤ (m : ℝ) + 2 * Real.sqrt (2 * (m : ℝ))) :
    (q - m) ^ 2 ≤ 8 * m := by
  have hdiff : ((q - m : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 * (m : ℝ)) := by
    rw [Nat.cast_sub hmq]
    linarith
  have hsq : (((q - m : ℕ) : ℝ)) ^ 2 ≤
      (2 * Real.sqrt (2 * (m : ℝ))) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hdiff
  have hsqrt : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hreal : (((q - m : ℕ) : ℝ)) ^ 2 ≤ 8 * (m : ℝ) := by
    nlinarith
  exact_mod_cast hreal

/-- Any multiplier whose square exceeds the comparison error at the threshold
separates the two decision problems. -/
theorem gap_reduction_of_separation {p m k t : ℕ}
    (hm : m ≤ t * p)
    (herror : (t * p - m) ^ 2 ≤ 8 * m)
    (hsep : 8 * (t * k) < t ^ 2) :
    p ≤ k ↔ m ≤ t * k := by
  constructor
  · intro hp
    exact le_trans hm (Nat.mul_le_mul_left t hp)
  · intro hmk
    by_contra hp
    have hkp : k + 1 ≤ p := by omega
    have hmul := Nat.mul_le_mul_left t hkp
    have hsub := Nat.sub_add_cancel hm
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    have hgap : t ≤ t * p - m := by omega
    have hsq : t ^ 2 ≤ (t * p - m) ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hgap hgap
    have he : 8 * m ≤ 8 * (t * k) := Nat.mul_le_mul_left 8 hmk
    omega

/-- The explicit multiplier in the proposed reduction has the required gap. -/
theorem multiplier_separation (k : ℕ) :
    8 * ((8 * k + 1) * k) < (8 * k + 1) ^ 2 := by
  nlinarith

/-- Decision equivalence at the amplified threshold, with no restriction on
`k` (including `k = 0`). -/
theorem gap_reduction {p m k : ℕ}
    (hm : m ≤ (8 * k + 1) * p)
    (herror : ((8 * k + 1) * p - m) ^ 2 ≤ 8 * m) :
    p ≤ k ↔ m ≤ (8 * k + 1) * k := by
  exact gap_reduction_of_separation hm herror (multiplier_separation k)

/-- At multiplier `8*n+1`, the additive error is strictly smaller than one
multiplier whenever the source optimum is at most `n`. -/
theorem rounding_interval {p m n : ℕ} (hp : p ≤ n)
    (hm : m ≤ (8 * n + 1) * p)
    (herror : ((8 * n + 1) * p - m) ^ 2 ≤ 8 * m) :
    m ≤ (8 * n + 1) * p ∧
      (8 * n + 1) * p < m + (8 * n + 1) := by
  refine ⟨hm, ?_⟩
  have hmn : m ≤ (8 * n + 1) * n :=
    le_trans hm (Nat.mul_le_mul_left _ hp)
  have hsep := multiplier_separation n
  have he := Nat.mul_le_mul_left 8 hmn
  by_contra h
  have hsub := Nat.sub_add_cancel hm
  have hgap : 8 * n + 1 ≤ (8 * n + 1) * p - m := by omega
  have hsq : (8 * n + 1) ^ 2 ≤ ((8 * n + 1) * p - m) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hgap hgap
  omega

/-- Integer ceiling recovery of the source optimum from the amplified optimum.
This formulation also handles the empty instance `n = 0`. -/
theorem exact_recovery {p m n : ℕ} (hp : p ≤ n)
    (hm : m ≤ (8 * n + 1) * p)
    (herror : ((8 * n + 1) * p - m) ^ 2 ≤ 8 * m) :
    p = (m + (8 * n + 1) - 1) / (8 * n + 1) := by
  have hinterval := rounding_interval hp hm herror
  have ht : 0 < 8 * n + 1 := by omega
  apply Eq.symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm p]
    omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p]
    omega

/-- A concrete cubic bound on the number of leaves of either output tree.
No lower bound on `k` is needed; `n ≥ 1` and `k ≤ n` suffice. -/
theorem output_leaf_bound {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    n * (8 * k + 1) ^ 2 ≤ 81 * n ^ 3 := by
  have hbase : 8 * k + 1 ≤ 9 * n := by omega
  have hsq : (8 * k + 1) ^ 2 ≤ (9 * n) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hbase hbase
  have hmul := Nat.mul_le_mul_left n hsq
  nlinarith

end Mraf
