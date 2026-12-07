# Contributing

Mathematical review, counterexamples, clearer exposition, and improvements to
the formalization are welcome.

## Reporting a mathematical issue

Please open an issue containing:

1. The repository commit and the relevant preprint theorem, lemma, or passage.
2. The precise statement and assumptions being questioned.
3. A counterexample, missing implication, or proposed correction, with enough
   detail to check it independently.

For tree examples, specify the leaf labels and both unrooted tree topologies.
For permutation examples, specify the permutation, inflation parameter, and
claimed partition values. Distinguish ordinary MRAF from the variant with
prescribed component endpoints, and state whether the budget varies with the
input.

## Proposing a change

Keep a pull request focused and explain the mathematical or practical reason
for it. Use the pinned Lean toolchain and dependency manifest. From `lean/`,
the existing reproduction procedure is:

```sh
lake exe cache get
python3 scripts/verify.py
```

Include the commands run and their results. If a check could not be completed,
state which one. For manuscript changes, compile the paper and check the
affected equations, references, and page layout.

Preserve the distinction between proved statements and explicit hypotheses.
In particular, `CaterpillarComparison` is an assumption of the formal recovery
and reduction results. Explain changes to theorem statements, assumptions, or
axiom dependencies, and update the documentation when declarations move or
change scope. Consult [the formalization audit](lean/AUDIT.md) before extending
claims about what Lean verifies.

Describe material AI assistance and credit any reused third-party work,
preserving its attribution and license notices. Repository discussion and CI
results should report the checks actually performed.
