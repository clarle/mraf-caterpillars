import Mraf.Optimum
import Mraf.Caterpillar
import Mraf.Gap

/-!
# The caterpillar reduction, with its external comparison premise exposed

The new amplification theorem is proved unconditionally in `Mraf.Optimum`.
The lower comparison (quartet optimum ≤ PIMS optimum) is proved here.
The upper square-root comparison is the explicitly named premise
`CaterpillarComparison`; it is Lemma 5 of the cited paper, interpreted for
the quartet specification. It is NOT postulated as a Lean axiom.

The final result below checks preservation of the YES/NO answer and a cubic
bound on the output length. It does NOT assert a fully formalized theorem
about Turing-machine polynomial time or NP-hardness.
-/

namespace Mraf

/-- The easy half of the comparison is proved from actual colorings. -/
theorem quartetMraf_le_sourceOpt {n : ℕ} (p : Fin n → Fin n) :
    quartetMraf p ≤ sourceOpt p := by
  obtain ⟨a, b, hab, ⟨C⟩⟩ := sourceOpt_spec p
  have h := quartetMraf_le ⟨C.toQuartet⟩
  simpa only [hab] using h

/-- External mathematical input: the paper's upper comparison, stated for
the concrete quartet-defined caterpillar optimum. This is a proposition,
not an axiom, and must be supplied to the conditional reduction theorems. -/
def CaterpillarComparison : Prop :=
  ∀ {n : ℕ} (p : Equiv.Perm (Fin n)),
    (sourceOpt p : ℝ) ≤ (quartetMraf p : ℝ) +
      2 * Real.sqrt (2 * (quartetMraf p : ℝ))

/-- A pointwise form of reduction correctness: only the comparison at the
one constructed target instance is needed. -/
theorem caterpillar_reduction_correct_of_bound {n : ℕ}
    (p : Equiv.Perm (Fin n)) (k : ℕ)
    (hbound : (sourceOpt (inflate p (8 * k + 1)) : ℝ) ≤
      (quartetMraf (inflate p (8 * k + 1)) : ℝ) +
        2 * Real.sqrt (2 * (quartetMraf (inflate p (8 * k + 1)) : ℝ))) :
    sourceOpt p ≤ k ↔
      quartetMraf (inflate p (8 * k + 1)) ≤ (8 * k + 1) * k := by
  have hm := quartetMraf_le_sourceOpt (inflate p (8 * k + 1))
  have hs := squared_error_of_sqrt_bound hm hbound
  have hamp := permutation_amplification p (t := 8 * k + 1) (by omega)
  rw [hamp] at hm hs
  exact gap_reduction hm hs

/-- The proposed decision reduction, conditional only on the explicitly
named upper comparison (among its mathematical combinatorial inputs). -/
theorem caterpillar_reduction_correct (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    sourceOpt p ≤ k ↔
      quartetMraf (inflate p (8 * k + 1)) ≤ (8 * k + 1) * k :=
  caterpillar_reduction_correct_of_bound p k (hcomparison _)

/-- One-call exact recovery of the PIMS optimum from the quartet optimum,
under the same explicit published comparison premise. -/
theorem caterpillar_exact_recovery (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) :
    sourceOpt p =
      (quartetMraf (inflate p (8 * n + 1)) + (8 * n + 1) - 1) /
        (8 * n + 1) := by
  have hm := quartetMraf_le_sourceOpt (inflate p (8 * n + 1))
  have hs := squared_error_of_sqrt_bound hm (hcomparison _)
  have hamp := permutation_amplification p (t := 8 * n + 1) (by omega)
  rw [hamp] at hm hs
  exact exact_recovery (sourceOpt_le_length p) hm hs

/-- A concrete permutation-and-budget decision instance. -/
structure Instance where
  size : ℕ
  permutation : Equiv.Perm (Fin size)
  budget : ℕ

def PimsYes (I : Instance) : Prop := sourceOpt I.permutation ≤ I.budget

def QuartetYes (I : Instance) : Prop := quartetMraf I.permutation ≤ I.budget

/-- The explicit many-one map at the level of finite permutation objects.
No optimum is evaluated to construct the output. -/
def reduction (I : Instance) : Instance where
  size := I.size * ((8 * I.budget + 1) * (8 * I.budget + 1))
  permutation := inflate I.permutation (8 * I.budget + 1)
  budget := (8 * I.budget + 1) * I.budget

theorem reduction_preserves_answer (hcomparison : CaterpillarComparison)
    (I : Instance) : PimsYes I ↔ QuartetYes (reduction I) :=
  caterpillar_reduction_correct hcomparison I.permutation I.budget

/-- A cubic *output-length* bound for normalized instances. A bound on output
length alone is not a formal polynomial-running-time proof. -/
theorem reduction_size_bound (I : Instance) (hn : 1 ≤ I.size)
    (hk : I.budget ≤ I.size) :
    (reduction I).size ≤ 81 * I.size ^ 3 := by
  simpa only [reduction, pow_two] using output_leaf_bound hn hk

/-- Positive normalized budgets produce at least 81 taxa, so the reduction's
nontrivial instances avoid exceptional small-tree conventions. -/
theorem reduction_size_at_least_81 (I : Instance) (hk : 1 ≤ I.budget)
    (hkn : I.budget ≤ I.size) : 81 ≤ (reduction I).size := by
  have hn : 1 ≤ I.size := hk.trans hkn
  have ht : 9 ≤ 8 * I.budget + 1 := by omega
  have hs : 81 ≤ (8 * I.budget + 1) * (8 * I.budget + 1) :=
    Nat.mul_le_mul ht ht
  have hmul := Nat.mul_le_mul_right ((8 * I.budget + 1) * (8 * I.budget + 1)) hn
  change 81 ≤ I.size * ((8 * I.budget + 1) * (8 * I.budget + 1))
  simp only [Nat.one_mul] at hmul
  exact hs.trans hmul

end Mraf
