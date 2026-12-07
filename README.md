# Maximum Relaxed Agreement Forests on Caterpillars

[![Lean verification](https://github.com/clarle/mraf-caterpillars/actions/workflows/lean.yml/badge.svg)](https://github.com/clarle/mraf-caterpillars/actions/workflows/lean.yml)
[![Preprint build](https://github.com/clarle/mraf-caterpillars/actions/workflows/paper.yml/badge.svg)](https://github.com/clarle/mraf-caterpillars/actions/workflows/paper.yml)

**Clarence Leung** · <clarence.leung@mail.mcgill.ca>

[Read the preprint](paper/mraf_caterpillars.pdf) ·
[LaTeX source](paper/main.tex) ·
[Paper-to-Lean map](docs/proof-map.md) ·
[Verification scope](docs/verification-scope.md)

This repository accompanies the preprint *Maximum Relaxed Agreement Forests
on Caterpillars* (December 6, 2026). It contains the written proof, editable
paper source, and a pinned Lean 4 project.

**Verification status:** the Lean development proves exact permutation
amplification and the output-size identity. Recovery and decision equivalence
for its quartet formulation are proved **assuming the explicit
`CaterpillarComparison` hypothesis**. The full graph-defined NP-completeness
theorem is established in the written argument and is not formalized end to
end in this repository.

## Main result

> Given two unrooted binary caterpillar phylogenetic trees on the same leaf set
> and a component budget $K$ supplied as part of the input, deciding whether
> they admit a relaxed agreement forest with at most $K$ components is
> NP-complete.

The problem is ordinary MRAF: no endpoints of forest components are
prescribed. The result addresses the caterpillar case left open by
[Ardévol Martínez et al.](https://doi.org/10.7155/jgaa.v30i1.2962).
Every fixed-budget case is already polynomial-time solvable; this result
does not settle fixed-parameter tractability in the component budget.

## Contributions

1. **Complexity on caterpillars.** The preprint establishes NP-completeness
   when both complete input trees are caterpillars and the budget varies with
   the input.
2. **Exact amplification and recovery.** A self-contained counting proof
   shows that inflating a permutation by a square layered gadget multiplies
   its minimum monotone-partition number exactly. Combining this with the
   published caterpillar comparison gives the hardness reduction and exact
   recovery of the source optimum from one MRAF query.
3. **Verification of the combinatorial core.** The Lean artifact checks
   amplification, exact output size, and the conditional recovery and
   decision statements, with a reproducible axiom audit.

For a permutation $\pi$, write $P(\pi)$ for its minimum number of increasing
or decreasing subsequences. If $H_t$ consists of $t$ decreasing blocks of
length $t$, arranged in increasing value order, the key identity is

$$P(\pi[H_t])=tP(\pi).$$

For $n=|\pi|\geq 1$, the manuscript takes $t=32n$ and obtains

$$
P(\pi)=\left\lceil \frac{M(\pi[H_{32n}])}{32n}\right\rceil,
$$

where $M$ is the caterpillar-MRAF optimum. Each constructed tree has
$1024n^3$ leaves. The comparison bound used in this step is an earlier
result; the preprint credits it and discusses related cochromatic-product
bounds.

## What Lean checks

| Statement | Formal status |
| --- | --- |
| Exact permutation amplification | Proved in Lean for every positive multiplier |
| Exact output length $1024n^3$ | Proved in Lean |
| Half-step interval, optimum recovery, and decision equivalence | Proved for the quartet objective, assuming `CaterpillarComparison` |
| Published caterpillar comparison | Cited result; explicit hypothesis in this formalization |
| Graph/quartet correspondence | Written explanation; outside the formalized chain |
| Source NP-hardness, encoded polynomial time, and NP membership | Written proof and citations; outside the formalized chain |

The central unconditional declaration is:

```lean
theorem Mraf.permutation_amplification
    {n t : ℕ} (p : Equiv.Perm (Fin n)) (ht : 0 < t) :
    sourceOpt (inflate p t) = t * sourceOpt p
```

The final formal decision equivalence retains its hypothesis:

```lean
theorem Mraf.uniform_reduction_correct
    (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) (k : ℕ) :
    sourceOpt p ≤ k ↔
      quartetMraf (inflate p (32 * n)) ≤ (32 * n) * k
```

See the [proof map](docs/proof-map.md) for declaration links and the
[verification scope](docs/verification-scope.md) for the remaining
formalization obligations. An axiom audit does not remove explicit theorem
hypotheses.

## Reproduce the Lean verification

Install [elan](https://github.com/leanprover/elan), clone the repository, and run:

```sh
cd lean
lake exe cache get
python3 scripts/verify.py
```

The project pins **Lean 4.19.0** and mathlib revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The verification script regenerates the combined source, builds the modular
project, checks the theorem types and axiom dependencies, and compiles the
combined source. It writes its results to `lean/verification/`.

The included logs are the recorded verification for the supplied artifact.
The live **Lean verification** workflow reports checks of the corresponding
GitHub commit. A successful run checks the scope described above; it does not
assert a full formalization of graph-defined NP-completeness.

## Build the paper and arXiv source package

With [Tectonic](https://tectonic-typesetting.github.io/) or a TeX Live
installation providing `latexmk`:

```sh
bash scripts/build_paper.sh
python3 scripts/package_arxiv.py
```

The first command rebuilds `paper/mraf_caterpillars.pdf`. The second creates
`dist/mraf_caterpillars_arxiv_source.zip`, containing the paper source and
the Lean project under `anc/lean/`, as described in the manuscript.
The separate **Preprint build** workflow compiles the TeX source and uploads
the PDF and source package as workflow artifacts.

## Repository guide

| Location | Contents |
| --- | --- |
| [`paper/`](paper/) | Preprint PDF, LaTeX source, and bibliography |
| [`lean/`](lean/) | Pinned Lean project and original verification records |
| [`docs/proof-map.md`](docs/proof-map.md) | Paper statements mapped to Lean declarations |
| [`docs/verification-scope.md`](docs/verification-scope.md) | Definitions, assumptions, and formalization boundary |
| [`docs/development.md`](docs/development.md) | Authorship, AI assistance, and repository provenance |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | Guidance for mathematical review and corrections |

## Citation

The preprint has no assigned arXiv identifier or DOI. Please cite the title,
author, year, and the repository version or commit used. GitHub's **Cite this
repository** menu is populated by [`CITATION.cff`](CITATION.cff).

```bibtex
@unpublished{Leung2026MrafCaterpillars,
  author = {Clarence Leung},
  title = {Maximum Relaxed Agreement Forests on Caterpillars},
  year = {2026},
  note = {Preprint with a partial Lean formalization},
  url = {https://github.com/clarle/mraf-caterpillars}
}
```

## AI assistance and review

As disclosed in the preprint, OpenAI's ChatGPT assisted with developing and
checking the argument, drafting the manuscript, and preparing the Lean
formalization. Clarence Leung is the sole listed author; no organizational
affiliation is listed.

Mathematical review and corrections are welcome through
[GitHub issues](https://github.com/clarle/mraf-caterpillars/issues).
Please distinguish the written theorem from the precise formal statements
and their hypotheses. Further provenance is recorded in
[`docs/development.md`](docs/development.md).
