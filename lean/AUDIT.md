# Semantic audit of the MRAF caterpillar formalization

## Scope

This audit checks that the Lean objects express the intended permutation and
caterpillar combinatorics. It does **not** promote a theorem with explicit
comparison hypotheses into an unconditional NP-hardness theorem. The final
build log and axiom report are the authority for compilation status.

## 1. The inflation is an actual permutation

`inflate p t` has type `Equiv.Perm (Fin (n * (t * t)))`, provided `p` is an
`Equiv.Perm (Fin n)`. Bijectivity therefore follows from the construction as a
composition of equivalences, not from an unproved claim about the coordinates.

The proved zero-based coordinate equations are:

- `flatten i r s = i*t*t + r*t + s` at the level of natural-number values;
- `inflate p t (flatten i r s) = p(i)*t*t + r*t + (t-1-s)` at that level.

Consequently each source entry is replaced by `t` decreasing blocks of length
`t`, with consecutive increasing value ranges between blocks. This is exactly
`p[H_t]`. The constructor also makes sense at `t=0`; the amplification theorem
correctly requires `t>0`.

`flatten_lt_flatten` proves the lexicographic position ordering. The theorem
`inflatedColoring_iff_sourceColoring` proves both directions between the four
gadget-color constraints and an ordinary monotone coloring of this actual
permutation. No extra assumption about gadget monochromaticity is present.
This bridge uses source injectivity through the permutation type: without it,
two gadgets could share a value interval, invalidating the claimed equivalence.

## 2. Source colors express ordinary PIMS

`SourceColoring p a b` assigns each position exactly one element of
`Fin a ⊕ Fin b`. A fiber of a left color is strictly increasing when its
positions are read in increasing order; a fiber of a right color is strictly
decreasing. Thus the nonempty fibers are disjoint monotone subsequences and
cover every position. Conversely, any partition into monotone subsequences
can label its increasing and decreasing parts with such colors.

Unused colors are permitted. They cannot lower `sourceOpt`, which minimizes
`a+b` over all feasible colorings. Every conventional partition supplies a
coloring with exactly its number of parts; every coloring supplies a
conventional partition with no more than its color budget. These two facts
identify the mathematical optimum. The project takes this coloring definition
as PIMS; it does not separately encode a list-of-lists definition and prove an
additional representation-equivalence theorem.

Singleton parts may take either orientation, as desired. Empty sequences have
a feasible zero-coloring. A nonempty sequence cannot have zero available
colors. Ties would be treated strictly, but the final amplification result is
applied only to injective sequences / permutations.

## 3. Quartet agreement and the inverse-order issue

For four positions `a<b<c<d`, an identity caterpillar displays `ab | cd`.
`SameQuartetSplit` requires either all values of `{a,b}` to precede all values
of `{c,d}`, or the reverse. These are exactly the two ways for the same pair
split to appear in the second caterpillar. Within-pair orders are unrestricted,
so the definition correctly permits swaps within end cherries.

`QuartetColoring` checks this condition for every monochromatic quartet.
Classes with zero, one, two, or three leaves agree vacuously, consistently with
the unique unrooted binary phylogenetic topology on at most three labels.

**Label convention:** the formal taxa are source positions `i`; the second
order sorts them by `p(i)`, so its list of labels is `p⁻¹`. This is not an
accidental inversion. Start with the paper's pair `(C(id), C(p))`, whose taxa
are values, and relabel each taxon `p(i)` as `i`. The pair becomes
`(C(p⁻¹), C(id))`. Swapping the two input trees gives exactly the formal pair.
Thus the intended objective agrees by simultaneous relabeling and symmetry;
no assumption that the PIMS optima of a permutation and its inverse agree is
needed.

The Lean file explicitly specifies quartets. It does not yet construct tree
graphs or prove the theorem that equality of all induced quartet splits
characterizes equality of induced unrooted binary phylogenetic trees.

## 4. Remaining obligations for an unconditional NP-hardness theorem

The following are external to the current core formalization:

1. **Comparison upper bound.** Prove the published bound
   `P(p) ≤ M(p) + 2*sqrt(2*M(p))` for the formal quartet objective, or equivalently
   prove the integer squared-error bound together with `M(p) ≤ P(p)`.
   Converting a given real inequality into the squared one is arithmetic and
   does not prove the biological/combinatorial comparison itself.
2. **Tree interpretation.** Define the actual unrooted binary caterpillars,
   restriction and suppression operations, and prove the quartet/induced-tree
   correspondence, including the relabeling and input-swap invariances above.
3. **Complexity source.** Formalize an encoding of PIMS and import/prove its
   NP-hardness, rather than treating its literature status as a Lean theorem.
4. **Polynomial reduction and membership.** Formalize encodings, computation
   of the output permutation and trees, the runtime bounds, and polynomial
   verification of a proposed agreement partition. A cubic bound on output
   leaf count alone is not a Turing-machine runtime proof. The original
   threshold-dependent reduction needs normalized budgets; the new uniform
   `32*n` construction has polynomial output size for every binary-encoded
   threshold and instead isolates the empty source instance.

The exact amplification theorem, the concrete permutation bridge, and the
gap-separation arithmetic can be fully checked independently of these
obligations. A conditional reduction theorem is valuable, but its hypothesis
must remain visible in any description of what Lean has established.

## 5. Uniform manuscript specialization

`Mraf/Uniform.lean` uses `t=32*n` and requires `n>0`. The source optimum is at
most `n`, so the target optimum is at most `32*n^2`. The squared comparison
then bounds the discrepancy by `16*n`; the formal arithmetic proof does not
need another analytic assumption. This yields ceiling recovery and decision
equivalence for arbitrary natural `k`. The explicit constructor has exactly
`1024*n^3` output positions, independently of `k`. These statements are
included in the current build and axiom audit.

## Reproducibility

- Lean: `leanprover/lean4:v4.19.0`, compiler commit `6caaee842e94`.
- Mathlib: tag `v4.19.0`, commit
  `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- `lake-manifest.json` pins transitive dependency revisions.
- On a normal Lean/elan installation, run `lake exe cache get`, then
  `lake build`, from the project directory. `lean-toolchain` selects the
  compiler automatically.
- Run `lake env lean Verify.lean` to print the main theorem statements and
  their axiom dependencies, and `lake env lean MrafCaterpillar.lean` to check
  the combined source file.
- No axiom or source modification was made to a dependency.
