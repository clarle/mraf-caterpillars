# From the preprint to the Lean declarations

This index maps the statements in
[the preprint](../paper/mraf_caterpillars.pdf) to the accompanying Lean
development. All Lean names below are in the namespace `Mraf`.

The preprint proves an NP-completeness theorem for graph-defined caterpillar
MRAF. The Lean development verifies its permutation-amplification core and a
conditional reduction for a quartet-defined objective. **There is no
end-to-end Lean formalization of Theorem 1.1.** See the
[verification scope](verification-scope.md) for the precise boundary.

## Statement index

| Preprint statement or proof step | Lean declaration | Source | Verification scope |
| --- | --- | --- | --- |
| Theorem 1.1: NP-completeness of ordinary MRAF on two unrooted binary caterpillars | No complete corresponding Lean theorem | [Written proof](../paper/main.tex) | The graph interpretation and complexity-theoretic conclusion are outside the formalization. |
| Proposition 2.2: the lower comparison inequality | `quartetMraf_le_sourceOpt` | [Reduction.lean](../lean/Mraf/Reduction.lean) | The inequality is proved for the concrete quartet objective. Its interpretation as a graph-defined tree objective remains external. |
| Proposition 2.2: the upper comparison inequality | `CaterpillarComparison` | [Reduction.lean](../lean/Mraf/Reduction.lean) | Defined as an explicit proposition, supplied as a hypothesis to later theorems; no Lean proof of it is included. |
| Lemma 3.1: local gadget dichotomy | `InflatedColoring.local_dichotomy` | [Amplification.lean](../lean/Mraf/Amplification.lean) | Proved from the definitions of a valid gadget coloring. |
| Theorem 3.2: exact amplification | `permutation_amplification` | [Optimum.lean](../lean/Mraf/Optimum.lean) | Proved for every finite permutation and every positive multiplier; does not require the caterpillar comparison. |
| Lemma 4.1: half-step interval | `uniform_half_step` | [Uniform.lean](../lean/Mraf/Uniform.lean) | Requires `CaterpillarComparison` and positive source length. |
| Lemma 4.1: ceiling recovery | `uniform_exact_recovery` | [Uniform.lean](../lean/Mraf/Uniform.lean) | Requires `CaterpillarComparison` and positive source length. |
| Equation (6): decision equivalence used in Theorem 1.1 | `uniform_reduction_correct` and `uniformReduction_preserves_answer` | [Uniform.lean](../lean/Mraf/Uniform.lean) | Proved for the quartet objective, conditional on `CaterpillarComparison`; accepts every natural threshold. |
| Exact output size in the reduction | `uniformReduction_size` | [Uniform.lean](../lean/Mraf/Uniform.lean) | Proves the finite-object size identity `1024 * n^3`; this is not an encoded running-time theorem. |
| Corollary 4.2: exact optimization recovery | `uniform_exact_recovery` | [Uniform.lean](../lean/Mraf/Uniform.lean) | The numerical recovery identity is proved under the comparison premise. The graph-oracle interpretation is supplied by the written argument. |
| Remark 3.3: the four-entry example and its inflated PIMS optimum | `example_inflated_values`, `example_source_optimum`, and `example_inflated_optimum` | [Example.lean](../lean/Mraf/Example.lean) | Kernel-checked PIMS statements. They do not assert that the example's MRAF optimum equals its PIMS optimum. |

## How the amplification proof is organized

1. [AmplificationDefs.lean](../lean/Mraf/AmplificationDefs.lean) defines
   increasing and decreasing source colors and the square gadget coloring.
2. [ResourceRank.lean](../lean/Mraf/ResourceRank.lean) proves the resource
   recoloring bound used for the lower bound. This is the formal proof's
   route to the source partition; it is not a verbatim formalization of
   Lemma 2.1's rank argument.
3. [Amplification.lean](../lean/Mraf/Amplification.lean) proves the local
   dichotomy, disjointness of color supports, and recovery of a source
   coloring.
4. [Inflation.lean](../lean/Mraf/Inflation.lean) constructs an actual finite
   permutation and connects its coordinates and ordinary monotone colorings
   to the gadget definitions.
5. [Optimum.lean](../lean/Mraf/Optimum.lean) defines the minimum objectives and
   proves the exact identity.

## Which reduction matches the preprint?

The preprint uses the multiplier `32 * n`; its formal specialization is
[Uniform.lean](../lean/Mraf/Uniform.lean). The earlier multipliers `8 * k + 1`
and `8 * n + 1` remain in
[Reduction.lean](../lean/Mraf/Reduction.lean) as additional verified results.
They should not be substituted for the uniform statement when checking the
preprint's displayed formulas.

The main entry points for inspection are
[Verify.lean](../lean/Verify.lean), which prints selected theorem types and
their axiom dependencies, and
[MrafCaterpillar.lean](../lean/MrafCaterpillar.lean), the generated combined
source. The [semantic audit](../lean/AUDIT.md) explains the taxon-label
convention and the inverse-order correspondence.
