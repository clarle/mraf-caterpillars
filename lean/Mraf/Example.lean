import Mraf.Optimum

/-!
# The four-entry teaching example

This is exactly the example used in the explanatory decomposition diagram:
`pi = (2,4,1,3)` in one-based notation and amplification factor `t = 2`.
All closed computations use kernel-checked `decide`, never `native_decide`.
-/

namespace Mraf

/-- The source permutation `(2,4,1,3)`, with zero-based `Fin` values. -/
def examplePerm : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv := by decide
  right_inv := by decide

/-- The explicit inflated permutation agrees with the teaching diagram. -/
theorem example_inflated_values :
    List.ofFn (fun i : Fin 16 => (inflate examplePerm 2 i).val + 1) =
      [6,5,8,7,14,13,16,15,2,1,4,3,10,9,12,11] := by
  decide

/-- Red positions 0,3 form the increasing subsequence `(2,3)`;
blue positions 1,2 form the decreasing subsequence `(4,1)`. -/
def exampleColoring : SourceColoring examplePerm 1 1 where
  color := ![Sum.inl 0, Sum.inr 0, Sum.inr 0, Sum.inl 0]
  inc := by decide
  dec := by decide

/-- Two colors are necessary as well as sufficient. -/
theorem example_source_optimum : sourceOpt examplePerm = 2 := by
  have hu : sourceOpt examplePerm ≤ 2 := sourceOpt_le exampleColoring
  have hl : 2 ≤ sourceOpt examplePerm := by
    by_contra h
    obtain ⟨a,b,hab,⟨C⟩⟩ := sourceOpt_spec examplePerm
    have hsum : a + b ≤ 1 := by omega
    cases a with
    | zero =>
      cases b with
      | zero => exact isEmptyElim (C.color 0)
      | succ b =>
        have hb : b = 0 := by omega
        subst b
        have blue (i : Fin 4) : C.color i = Sum.inr 0 := by
          cases hc : C.color i with
          | inl c => exact Fin.elim0 c
          | inr c =>
            have hc0 : c = 0 := by
              apply Fin.ext
              have := c.isLt
              omega
            exact congrArg Sum.inr hc0
        have hb := C.dec (i := 0) (j := 1) (by decide) (blue 0) (blue 1)
        change (3 : Fin 4) < 1 at hb
        exact (by decide : ¬ ((3 : Fin 4) < 1)) hb
    | succ a =>
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a
      subst b
      have red (i : Fin 4) : C.color i = Sum.inl 0 := by
        cases hc : C.color i with
        | inr c => exact Fin.elim0 c
        | inl c =>
          have hc0 : c = 0 := by
            apply Fin.ext
            have := c.isLt
            omega
          exact congrArg Sum.inl hc0
      have hr := C.inc (i := 1) (j := 2) (by decide) (red 1) (red 2)
      change (3 : Fin 4) < 0 at hr
      exact (by decide : ¬ ((3 : Fin 4) < 0)) hr
  omega

/-- The sixteen-entry inflated permutation has optimum exactly four. -/
theorem example_inflated_optimum : sourceOpt (inflate examplePerm 2) = 4 := by
  rw [permutation_amplification examplePerm (by decide : 0 < 2), example_source_optimum]

end Mraf
