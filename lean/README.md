# MRAF on caterpillars: Lean 4 formalization

## Status and main result

This project contains a machine-checked proof of the **exact PIMS amplification
lemma** developed in the accompanying mathematical argument:

\[
P(\pi[H_t])=tP(\pi) \qquad (t>0).
\]

The theorem is about an actual finite permutation, not an abstract function
assumed to have this property. It proves the local gadget dichotomy, the
lifting construction, the lower-bound recovery, and the equivalence between
the gadget coordinates and the explicit inflated permutation.

The project also checks the arithmetic gap reduction, its exact optimization
recovery formula, a concrete quartet formulation of caterpillar agreement,
and a cubic bound on the output length. The final reduction theorem is
**conditional on the published upper comparison bound**, visibly passed as
an argument named `hcomparison`.

**This is not yet an unconditional, end-to-end Lean proof that graph-defined
caterpillar MRAF is NP-hard or NP-complete.** The precise remaining obligations
are listed below. No theorem in the project is named or advertised as such a
complete complexity result.

## Manuscript version: the uniform multiplier

The module `Mraf/Uniform.lean` supplies the `t = 32*n` specialization used in
the manuscript. It proves the half-step interval

\[
m\le 32nP(\pi)\le m+16n,
\qquad m=\operatorname{quartetMraf}(\pi[H_{32n}]),
\]

the rounding identity, and the decision equivalence for **every** natural
threshold `k`, with no `k <= n` hypothesis. Its main theorem is:

```lean
theorem Mraf.uniform_reduction_correct
    (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) (k : ℕ) :
    sourceOpt p ≤ k ↔
      quartetMraf (inflate p (32 * n)) ≤ (32 * n) * k
```

`uniform_exact_recovery` proves the integer ceiling formula, and
`uniformReduction_size` proves that the output has exactly `1024*n^3` taxa.
The positive-size premise reflects the manuscript's separate treatment of
the empty source instance. The earlier `8*k+1` and `8*n+1` results remain in
`Mraf/Reduction.lean` as alternative specializations; the manuscript uses
the new uniform module. All comparison-dependent statements retain the
visible `hcomparison` premise.

## Reproduce the verification

The project pins Lean **4.19.0** and mathlib **v4.19.0**. The mathlib commit is
`c44e0c8ee63ca166450922a373c7409c5d26b00b`; the manifest pins its dependencies.

With Lean's `elan`/`lake` tools installed, unpack the project, enter its folder,
and run:

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The first command downloads the compiled mathlib dependencies. The second
checks the project's modules. The third prints the important theorem types
and their axiom dependencies. Downloading mathlib requires network access and
substantial disk space; the source archive intentionally does not contain
the compiler or dependency caches.

For convenient reading, `MrafCaterpillar.lean` combines the mathematical source
into a single file importing only `Mathlib`. Within this project's environment:

```sh
lake env lean MrafCaterpillar.lean
```

`verification/build.log`, `verification/axioms.log`, and
`verification/standalone.log` record the checks actually run for this release.

## The main theorem in Lean

```lean
theorem Mraf.permutation_amplification
    {n t : ℕ} (p : Equiv.Perm (Fin n)) (ht : 0 < t) :
    sourceOpt (inflate p t) = t * sourceOpt p
```

Here:

- `Equiv.Perm (Fin n)` is a bijection of the positions `0,...,n-1`.
- `sourceOpt p` is the minimum total number of increasing and decreasing
  subsequences in a partition of the permutation.
- `inflate p t` is a bijection on `n*t*t` positions, constructed by composing
  explicit finite equivalences.
- `ht` is the only mathematical premise beyond the permutation type.

The exact zero-based coordinates are:

\[
\operatorname{position}(i,r,s)=it^2+rt+s,
\qquad
\operatorname{value}(i,r,s)=p(i)t^2+rt+(t-1-s).
\]

The definition of `inflate` has an inverse by construction. The coordinate
formulas and lexicographic order comparisons are themselves proved in Lean.

## What each module verifies

| Module | Contents | Mathematical status |
|---|---|---|
| `Mraf/AmplificationDefs.lean` | Oriented source and grid colorings | Concrete definitions |
| `Mraf/ResourceRank.lean` | Compress disjoint color-resource sets along a transitive relation | Unconditional theorem |
| `Mraf/Amplification.lean` | Local dichotomy, support disjointness, lift and recovery | Unconditional theorems |
| `Mraf/Inflation.lean` | Actual permutation, coordinate formulas, both directions of the coloring equivalence | Unconditional theorems |
| `Mraf/Optimum.lean` | Minimum objectives and exact amplification of an actual permutation | Unconditional theorems |
| `Mraf/Caterpillar.lean` | Quartet agreement, minimum quartet partition, monotone-to-quartet conversion | Concrete definitions and unconditional theorems |
| `Mraf/Gap.lean` | Threshold separation, square-root conversion, rounding, output bound | Arithmetic theorems with displayed numeric premises |
| `Mraf/Reduction.lean` | Explicit reduction map, answer preservation, exact recovery | Answer preservation/recovery require the displayed comparison premise |
| `Mraf/Uniform.lean` | Manuscript multiplier `32*n`, half-step interval, answer preservation for arbitrary thresholds, exact recovery and exact cubic size | Comparison-dependent conclusions retain the displayed comparison premise |
| `Mraf/Example.lean` | The four-entry teaching example and its exact optima | Unconditional theorems and kernel-checked finite computations |

`Mraf.lean` imports the complete project. `Verify.lean` audits the important
statements. `AUDIT.md` explains the semantic correspondence with the intended
mathematical problem.

## How the lower-bound proof works

An inflated gadget consists of `t` decreasing rows of `t` entries each. A
global increasing color can occur at most once in a row. A global decreasing
color cannot meet two different rows in the same gadget.

Suppose fewer than `t` increasing colors meet a gadget. Every row must then
contain a decreasing-colored entry. Those `t` rows require distinct decreasing
colors. Consequently every gadget meets at least `t` increasing colors or at
least `t` decreasing colors. The proof counts colors actually meeting the
gadget; it never assumes a gadget has a single color.

Assign a source entry to `X` when its gadget meets at least `t` increasing
colors, and to `Y` otherwise. On `X`, an inversion in the source permutation
forces the two gadgets' increasing-color sets to be disjoint. We need to
compress these sets into at most `a/t` increasing source colors.

The checked proof avoids assuming a separate Dilworth or Mirsky theorem.
For each source entry `v`, let `U(v)` be the union of the resource sets of all
its predecessors under the inversion relation, including `v` itself. If
`u` precedes `v`, transitivity gives `U(u) ⊆ U(v)`, while the resources of `v`
are disjoint from `U(u)`. Therefore:

\[
|U(v)|\ge |U(u)|+t,
\qquad t\le |U(v)|\le a.
\]

The color `floor(|U(v)|/t)-1` is below `floor(a/t)` and strictly increases
across inversions. Equal-colored source entries must consequently form
increasing subsequences. The same argument on `Y`, using noninversions and
decreasing colors, uses at most `floor(b/t)` decreasing source colors.

Together with the explicit column/row lifting construction, this proves both
directions of the exact amplification equality. All of these steps are
proved in the supplied Lean source.

## The reduction and its explicit premise

The target used by the Lean project is `quartetMraf p`: the minimum number of
classes in which every quartet agrees between the identity order and the
order of `p`'s values. For four positions `a<b<c<d`, agreement means that
`{p(a),p(b)}` precedes `{p(c),p(d)}`, or the reverse. Within-pair order is
unrestricted, which permits cherry swaps. Classes of at most three taxa
agree vacuously.

The easy comparison is proved:

\[
\operatorname{quartetMraf}(p)\le P(p).
\]

The upper comparison is represented by this **explicit proposition**:

```lean
def CaterpillarComparison : Prop :=
  ∀ {n : ℕ} (p : Equiv.Perm (Fin n)),
    (sourceOpt p : ℝ) ≤ (quartetMraf p : ℝ) +
      2 * Real.sqrt (2 * (quartetMraf p : ℝ))
```

It is the mathematical content of Lemma 5 of the cited MRAF paper, interpreted
for the quartet specification. The project does not prove this proposition
or silently declare it as an axiom. Its consumers visibly require a proof.

With that premise, Lean proves:

```lean
theorem Mraf.caterpillar_reduction_correct
    (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    sourceOpt p ≤ k ↔
      quartetMraf (inflate p (8 * k + 1)) ≤ (8 * k + 1) * k
```

The pointwise theorem `caterpillar_reduction_correct_of_bound` needs the
comparison only for the one constructed target instance. The global premise
is a convenience for reusable reduction and optimization statements.

The constructor `reduction : Instance → Instance` computes the output
permutation and threshold without evaluating either optimum. For
`1 ≤ n` and `k ≤ n`, Lean checks the concrete output-size bound

\[
N=n(8k+1)^2\le81n^3.
\]

For positive normalized budgets, it also proves `N ≥ 81`. The numerical
equivalence remains valid at `k=0`; the size theorem and the connection to a
polynomial complexity reduction state their needed normalization explicitly.

At `t=8n+1`, Lean also proves the exact recovery formula

\[
P(p)=\left\lceil\frac{\operatorname{quartetMraf}(p[H_t])}{t}\right\rceil
    =\frac{\operatorname{quartetMraf}(p[H_t])+t-1}{t},
\]

where the last division is natural-number division.

## The same example as the diagram

The supplied example uses `p=(2,4,1,3)` and `t=2`. Lean checks that its inflated
permutation is

\[
(6,5,8,7,\;14,13,16,15,\;2,1,4,3,\;10,9,12,11).
\]

It proves that the source optimum is exactly `2`, using the increasing
subsequence `(2,3)` and the decreasing subsequence `(4,1)`, and excluding every
one-color partition. It then proves that the inflated PIMS optimum is exactly
`4` by the general amplification theorem. These are PIMS optima, not a claim
that this example's MRAF optimum equals four.

## Trust and remaining formalization work

There are no `sorry` or `admit` proof placeholders, no added mathematical
`axiom` declarations, and no uses of `native_decide` in the delivered proof
code. The printed axiom dependencies are only the standard Lean/mathlib
foundations `propext`, `Classical.choice`, and `Quot.sound`.

**An axiom audit does not make a conditional theorem unconditional.**
`hcomparison` is an ordinary theorem argument and appears in the theorem's
type; it therefore is not an axiom dependency. Both the statements and the
axiom report must be inspected.

To obtain an unconditional Lean theorem about NP-hardness of actual
caterpillar MRAF, the following work remains:

1. Prove `CaterpillarComparison` for the concrete quartet objective. This
   involves extracting monotone interiors from agreeing caterpillar
   components and covering the exceptional entries with the stated bound.
2. Define actual unrooted binary caterpillar graphs, induced trees, and
   suppression of degree-two vertices, and prove that the quartet
   specification is equivalent to the intended graph/tree agreement
   relation. The simultaneous relabeling and input-swap convention is
   explained in `AUDIT.md`.
3. Formalize the input encodings, import or prove PIMS NP-hardness, and prove
   a polynomial-time bound for the concrete reduction under those encodings.
   A cubic output-size bound alone does not prove polynomial running time.
4. For the stronger NP-completeness claim, formalize the polynomial certificate
   verifier and membership in NP. The uniform manuscript construction already
   accepts arbitrary binary-encoded budgets; its separate empty-instance
   handling must be represented in an end-to-end encoded reduction.

The next mathematical lemma to formalize is item 1. The new amplification
argument already stands independently of all four remaining obligations.

## Sources

- V. Ardévol Martínez et al., *Relaxed Agreement Forests of Phylogenetic
  Trees*, Journal of Graph Algorithms and Applications 30(1), 25–46 (2026).
  Lemma 5 supplies the comparison used as an explicit premise.
  [Paper](https://jgaa.info/index.php/jgaa/article/download/2962/3019/3573),
  [DOI](https://doi.org/10.7155/jgaa.v30i1.2962).
- P. Heggernes et al., *Fixed-parameter algorithms for Cochromatic Number and
  Disjoint Rectangle Stabbing via Iterative Localization*, Information and
  Computation 231, 109–116 (2013). The PIMS complexity fact remains a
  literature input, not a proved Lean theorem in this project.
  [Author manuscript](https://sites.cs.ucsb.edu/~daniello/papers/cochromaticjversion.pdf),
  [DOI](https://doi.org/10.1016/j.ic.2013.08.007).
- Clarence Leung, *Maximum Relaxed Agreement Forests on Caterpillars*,
  accompanying manuscript. This source archive formalizes its permutation
  amplification argument and conditional reduction as described above;
  finite computational checks are not used as proof premises.
