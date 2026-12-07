# Development and provenance

## Authorship

The accompanying preprint, *Maximum Relaxed Agreement Forests on Caterpillars*,
lists Clarence Leung as its sole author, with contact address
<clarence.leung@mail.mcgill.ca>. It lists no organizational affiliation.

As disclosed in the manuscript, OpenAI's ChatGPT assisted with developing and
checking the argument, drafting the manuscript, and preparing the Lean
formalization. The work was developed through interaction with the author.
This repository records that assistance without making an autonomous-discovery
claim. Independent expert review is not documented here.

## What the verification record means

The preprint contains the graph-defined NP-completeness argument. The Lean
artifact verifies exact permutation amplification and the output-size identity.
Recovery and decision equivalence for its quartet formulation take
`CaterpillarComparison` as an explicit hypothesis. The graph interpretation,
published comparison, source NP-hardness, encoded polynomial-time computation,
and NP membership remain outside the formalized chain.

The existing artifact pins Lean 4.19.0 and its Mathlib dependencies. Included
verification logs describe the runs that produced them; a later successful CI
run is a separate verification event. Reproduction instructions are in the
[Lean README](../lean/README.md), and the detailed definition and dependency
audit is in [AUDIT.md](../lean/AUDIT.md). When reporting a check, identify the
commit, toolchain, command, and observed result.

## Repository organization

The organization draws on public research artifacts from frontier labs:

- [Anthropic's formal-math repository](https://github.com/anthropics/formal-math)
  provides pinned Lake projects and explicit build instructions. Its
  [paper-to-Lean index documentation](https://github.com/anthropics/formal-math/blob/main/eth/proof/README.md)
  illustrates how to connect numbered paper statements to formal declarations.
- [Anthropic's Fermat's Last Theorem repository](https://github.com/anthropics/fermats-last-theorem)
  foregrounds the precise theorem statement, proof path, verification commands,
  and attribution.
- [Google DeepMind's LEAP release](https://github.com/google-deepmind/superhuman/blob/main/leap/README.md)
  links the paper, proof results, original statements, and citation information.

These examples inform presentation and reproducibility. This project's own
verification scope is the partial formalization described above; the cited
projects' additional checks or certifications are not claimed here.
