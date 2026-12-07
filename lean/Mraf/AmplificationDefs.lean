import Mathlib

namespace Mraf

/-- An oriented monotone partition of a finite sequence. Unused colors are allowed. -/
structure SourceColoring {n : ℕ} (p : Fin n → Fin n) (a b : ℕ) where
  color : Fin n → Fin a ⊕ Fin b
  inc : ∀ {i j : Fin n} {c : Fin a}, i < j →
    color i = Sum.inl c → color j = Sum.inl c → p i < p j
  dec : ∀ {i j : Fin n} {c : Fin b}, i < j →
    color i = Sum.inr c → color j = Sum.inr c → p j < p i

/-- An oriented monotone partition of the square-grid inflation.

The point `(i,r,s)` occupies position `i*t*t+r*t+s` and has value
`p i*t*t+r*t+(t-1-s)`. The four conditions express the exact monotonicity
constraints: different gadgets follow the source permutation; inside one
gadget increasing colors cannot repeat in a row and decreasing colors
cannot span rows.
-/
structure InflatedColoring {n : ℕ} (p : Fin n → Fin n) (t a b : ℕ) where
  color : Fin n → Fin t → Fin t → Fin a ⊕ Fin b
  inc_between : ∀ {i j : Fin n} {r s r' s' : Fin t} {c : Fin a}, i < j →
    color i r s = Sum.inl c → color j r' s' = Sum.inl c → p i < p j
  dec_between : ∀ {i j : Fin n} {r s r' s' : Fin t} {c : Fin b}, i < j →
    color i r s = Sum.inr c → color j r' s' = Sum.inr c → p j < p i
  inc_row : ∀ {i : Fin n} {r s s' : Fin t} {c : Fin a},
    color i r s = Sum.inl c → color i r s' = Sum.inl c → s = s'
  dec_rows : ∀ {i : Fin n} {r r' s s' : Fin t} {c : Fin b},
    color i r s = Sum.inr c → color i r' s' = Sum.inr c → r = r'

end Mraf
