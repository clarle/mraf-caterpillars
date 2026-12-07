# Verification scope and reproducibility

## What the preprint and the formalization establish

The [preprint](../paper/mraf_caterpillars.pdf) proves that ordinary MRAF is
NP-complete when both input trees are unrooted binary caterpillars and the
component budget is part of the input. Its proof is a conventional
mathematical argument using cited results.

The accompanying Lean development provides **partial formal verification**:

- It proves the exact permutation-amplification theorem.
- It verifies the concrete permutation construction, coloring
  correspondence, and the exact output-size identity.
- It proves recovery and decision equivalence for a quartet-defined objective
  **given an explicit comparison hypothesis**.

**The repository does not contain an end-to-end Lean proof of the
graph-defined NP-completeness theorem.** A successful CI run checks the
formalized statements with their displayed hypotheses; it does not discharge
the remaining obligations listed below.

## Unconditional amplification

The central theorem is:

```lean
theorem Mraf.permutation_amplification
    {n t : ℕ} (p : Equiv.Perm (Fin n)) (ht : 0 < t) :
    sourceOpt (inflate p t) = t * sourceOpt p
```

Here `sourceOpt` is the minimum number of increasing and decreasing colors
needed to partition the positions of the permutation, and `inflate` constructs
an explicit finite permutation. Beyond those definitions, the scaling identity
requires only the displayed positivity condition on `t`.

## The comparison premise is explicit

[Reduction.lean](../lean/Mraf/Reduction.lean) defines:

```lean
def CaterpillarComparison : Prop :=
  ∀ {n : ℕ} (p : Equiv.Perm (Fin n)),
    (sourceOpt p : ℝ) ≤ (quartetMraf p : ℝ) +
      2 * Real.sqrt (2 * (quartetMraf p : ℝ))
```

This proposition expresses the published upper comparison bound for the
formal quartet objective. The project neither proves it nor declares it as
an axiom. A proof is required as an argument of the reduction theorems.
For the construction used in the manuscript:

```lean
theorem Mraf.uniform_reduction_correct
    (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) (k : ℕ) :
    sourceOpt p ≤ k ↔
      quartetMraf (inflate p (32 * n)) ≤ (32 * n) * k
```

The target is `quartetMraf`, defined by agreement of every monochromatic
quartet. The [semantic audit](../lean/AUDIT.md) explains its intended relation
to caterpillar trees, including the relabeling and input-swap convention.
That interpretation has not itself been formalized.

## Remaining obligations for complete formalization

1. Prove `CaterpillarComparison` for the concrete quartet objective.
2. Define the graph-based input trees, restriction and suppression operations,
   and prove the graph/quartet correspondence.
3. Formalize the source problem's NP-hardness, input encodings, and the
   polynomial-time reduction, including the empty source instance. The proved
   cubic output-size identity alone is not a running-time proof.
4. Formalize the polynomial certificate verifier and NP membership.

The mathematical paper supplies these parts through its written arguments
and cited results. Their absence from the formal artifact limits the scope of
machine checking.

## Reproduce the Lean checks

The [toolchain file](../lean/lean-toolchain) selects Lean **4.19.0**.
[lake-manifest.json](../lean/lake-manifest.json) pins mathlib **v4.19.0** at
commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` and pins its transitive
dependencies.

With `elan` installed, run from the repository root:

```sh
cd lean
lake exe cache get
python3 scripts/verify.py
```

The verifier regenerates the combined source, runs `lake build`, audits the
selected theorem types and axiom dependencies through `Verify.lean`, and
checks `MrafCaterpillar.lean` separately. It writes logs and a hash report to
`lean/verification/`. The first command downloads compiled mathlib
dependencies; the repository does not include the compiler or dependency
caches.

The [CI workflow](../.github/workflows/lean.yml) installs the selected
toolchain and retrieves mathlib before invoking that same verifier. It uses
read-only repository permissions and does not commit generated reports.
Actions are pinned to immutable official repository commits. The setup
action's build, test, and lint steps are disabled so `scripts/verify.py` is
the single entry point for the build and proof audit.

## Reading the verification evidence

The committed [verification report](../lean/verification/report.json) records
the supplied artifact's earlier successful build, its source hashes, and
axiom dependencies for 20 named theorems. The
[axiom log](../lean/verification/axioms.log) also displays the main theorem
types. These recorded results should be distinguished from the outcome of a
particular GitHub Actions run.

CI removes the recorded report and logs in its temporary working copy before
verification, so a failed run cannot upload the previous successful report
as fresh evidence. Its run artifact contains the logs generated by that run
and the checked commit identifier. A new `report.json` is produced only after
all verifier steps succeed. If a run fails, its artifact can contain only the
partial logs produced before the failure.

The expected axiom dependencies are the standard Lean/mathlib foundations
`propext`, `Classical.choice`, and `Quot.sound`. The verifier rejects
`sorryAx` and unexpected axiom dependencies in its named-theorem audit.
It is not an audit of every declaration in all dependencies.

**An axiom audit does not remove a theorem's hypotheses.**
`hcomparison` is an ordinary argument, so it does not appear as an axiom
dependency. Read both the theorem types and their dependency reports when
assessing what has been checked.

For statement-by-statement navigation, see the
[proof map](proof-map.md). The existing
[Lean README](../lean/README.md) and
[semantic audit](../lean/AUDIT.md) provide the detailed definitions and
proof organization.
