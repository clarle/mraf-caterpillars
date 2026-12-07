import Mraf.AmplificationDefs

namespace Mraf

/-- Lexicographic coordinates of a point in the inflated permutation. -/
abbrev Grid (n t : ℕ) := Fin n × Fin t × Fin t

/-- Flatten the gadget, row, and column coordinates into an ordinary position. -/
def gridEquiv (n t : ℕ) : Grid n t ≃ Fin (n * (t * t)) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) (finProdFinEquiv (m := t) (n := t))).trans
    (finProdFinEquiv (m := n) (n := t * t))

def flatten {n t : ℕ} (i : Fin n) (r s : Fin t) : Fin (n * (t * t)) :=
  gridEquiv n t (i, r, s)

/-- The explicit zero-based position formula. -/
@[simp] theorem flatten_val {n t : ℕ} (i : Fin n) (r s : Fin t) :
    (flatten i r s).val = i.val * (t * t) + r.val * t + s.val := by
  simp [flatten, gridEquiv, finProdFinEquiv]
  ring

/-- The actual permutation inflation: the source permutes gadgets, each row reverses. -/
def inflate {n : ℕ} (p : Equiv.Perm (Fin n)) (t : ℕ) :
    Equiv.Perm (Fin (n * (t * t))) :=
  (gridEquiv n t).symm.trans
    ((Equiv.prodCongr p (Equiv.prodCongr (Equiv.refl (Fin t)) Fin.revPerm)).trans
      (gridEquiv n t))

@[simp] theorem inflate_flatten {n t : ℕ} (p : Equiv.Perm (Fin n))
    (i : Fin n) (r s : Fin t) :
    inflate p t (flatten i r s) = flatten (p i) r s.rev := by
  simp [inflate, flatten, Fin.revPerm]

/-- The explicit zero-based inflated value formula. -/
theorem inflate_flatten_val {n t : ℕ} (p : Equiv.Perm (Fin n))
    (i : Fin n) (r s : Fin t) :
    (inflate p t (flatten i r s)).val =
      (p i).val * (t * t) + r.val * t + (t - 1 - s.val) := by
  rw [inflate_flatten, flatten_val]
  simp [Fin.val_rev, Nat.sub_sub, Nat.add_comm]

/-- The product equivalence orders the first coordinate before the second. -/
theorem product_index_lt_iff {m n : ℕ} (x y : Fin m × Fin n) :
    finProdFinEquiv x < finProdFinEquiv y ↔
      x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  have hx := x.2.isLt
  have hy := y.2.isLt
  change x.2.val + n * x.1.val < y.2.val + n * y.1.val ↔ _
  constructor
  · intro h
    rcases lt_trichotomy x.1 y.1 with hxy | hxy | hxy
    · exact Or.inl hxy
    · right
      refine ⟨hxy, ?_⟩
      have he := congrArg Fin.val hxy
      change x.2.val < y.2.val
      rw [he] at h
      omega
    · have hh : y.1.val + 1 ≤ x.1.val := hxy
      have hm := Nat.mul_le_mul_left n hh
      nlinarith
  · rintro (h | ⟨h, hh⟩)
    · have hh : x.1.val + 1 ≤ y.1.val := h
      have hm := Nat.mul_le_mul_left n hh
      nlinarith
    · have he := congrArg Fin.val h
      change x.2.val < y.2.val at hh
      rw [he]
      omega

/-- Flattening agrees exactly with the lexicographic order of the coordinates. -/
theorem flatten_lt_flatten {n t : ℕ} (i j : Fin n) (r s r' s' : Fin t) :
    flatten i r s < flatten j r' s' ↔
      i < j ∨ i = j ∧ (r < r' ∨ r = r' ∧ s < s') := by
  simp only [flatten, gridEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map_apply, Prod.fst, Prod.snd, product_index_lt_iff, Prod.mk.injEq]

/-- Every ordinary position has unique gadget, row, and column coordinates. -/
theorem exists_flatten {n t : ℕ} (x : Fin (n * (t * t))) :
    ∃ (i : Fin n) (r s : Fin t), flatten i r s = x := by
  obtain ⟨⟨i, r, s⟩, h⟩ := (gridEquiv n t).surjective x
  exact ⟨i, r, s, h⟩

/-- Convert the explicit gadget constraints into an ordinary monotone partition. -/
def InflatedColoring.toSource {n t a b : ℕ} {p : Equiv.Perm (Fin n)}
    (C : InflatedColoring p t a b) : SourceColoring (Mraf.inflate p t) a b where
  color x := let q := (gridEquiv n t).symm x; C.color q.1 q.2.1 q.2.2
  inc := by
    intro x y c hxy hx hy
    obtain ⟨i, r, s, rfl⟩ := exists_flatten x
    obtain ⟨j, r', s', rfl⟩ := exists_flatten y
    simp only [flatten, Equiv.symm_apply_apply] at hx hy
    change C.color i r s = Sum.inl c at hx
    change C.color j r' s' = Sum.inl c at hy
    rw [inflate_flatten, inflate_flatten, flatten_lt_flatten]
    rcases (flatten_lt_flatten i j r s r' s').mp hxy with hij | ⟨hij, hrs⟩
    · exact Or.inl (C.inc_between hij hx hy)
    · subst j
      rcases hrs with hrr | ⟨hrr, hss⟩
      · exact Or.inr ⟨rfl, Or.inl hrr⟩
      · subst r'
        have hs := C.inc_row hx hy
        exact False.elim ((ne_of_lt hss) hs)
  dec := by
    intro x y c hxy hx hy
    obtain ⟨i, r, s, rfl⟩ := exists_flatten x
    obtain ⟨j, r', s', rfl⟩ := exists_flatten y
    simp only [flatten, Equiv.symm_apply_apply] at hx hy
    change C.color i r s = Sum.inr c at hx
    change C.color j r' s' = Sum.inr c at hy
    rw [inflate_flatten, inflate_flatten, flatten_lt_flatten]
    rcases (flatten_lt_flatten i j r s r' s').mp hxy with hij | ⟨hij, hrs⟩
    · exact Or.inl (C.dec_between hij hx hy)
    · subst j
      have hrr := C.dec_rows hx hy
      subst r'
      rcases hrs with h | ⟨_, hss⟩
      · exact False.elim (lt_irrefl _ h)
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Fin.rev_lt_rev.mpr hss⟩⟩

/-- An ordinary partition of the inflated permutation satisfies all gadget constraints. -/
def SourceColoring.toInflated {n t a b : ℕ} {p : Equiv.Perm (Fin n)}
    (C : SourceColoring (Mraf.inflate p t) a b) : InflatedColoring p t a b where
  color i r s := C.color (flatten i r s)
  inc_between := by
    intro i j r s r' s' c hij hi hj
    have hpos := (flatten_lt_flatten i j r s r' s').mpr (Or.inl hij)
    have hval := C.inc hpos hi hj
    rw [inflate_flatten, inflate_flatten, flatten_lt_flatten] at hval
    rcases hval with h | ⟨h, _⟩
    · exact h
    · exact False.elim ((ne_of_lt hij) (p.injective h))
  dec_between := by
    intro i j r s r' s' c hij hi hj
    have hpos := (flatten_lt_flatten i j r s r' s').mpr (Or.inl hij)
    have hval := C.dec hpos hi hj
    rw [inflate_flatten, inflate_flatten, flatten_lt_flatten] at hval
    rcases hval with h | ⟨h, _⟩
    · exact h
    · exact False.elim ((ne_of_lt hij) (p.injective h).symm)
  inc_row := by
    intro i r s s' c hs hs'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos := (flatten_lt_flatten i i r s r s').mpr
        (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩)
      have hval := C.inc hpos hs hs'
      simp only [inflate_flatten, flatten_lt_flatten, lt_self_iff_false, true_and,
        false_or, Fin.rev_lt_rev] at hval
      exact (not_lt_of_ge (le_of_lt hlt)) hval
    · have hpos := (flatten_lt_flatten i i r s' r s).mpr
        (Or.inr ⟨rfl, Or.inr ⟨rfl, hgt⟩⟩)
      have hval := C.inc hpos hs' hs
      simp only [inflate_flatten, flatten_lt_flatten, lt_self_iff_false, true_and,
        false_or, Fin.rev_lt_rev] at hval
      exact (not_lt_of_ge (le_of_lt hgt)) hval
  dec_rows := by
    intro i r r' s s' c hs hs'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos := (flatten_lt_flatten i i r s r' s').mpr
        (Or.inr ⟨rfl, Or.inl hlt⟩)
      have hval := C.dec hpos hs hs'
      rw [inflate_flatten, inflate_flatten, flatten_lt_flatten] at hval
      rcases hval with h | ⟨_, h | ⟨h, _⟩⟩
      · exact lt_irrefl _ h
      · exact (not_lt_of_ge (le_of_lt hlt)) h
      · exact (ne_of_lt hlt) h.symm
    · have hpos := (flatten_lt_flatten i i r' s' r s).mpr
        (Or.inr ⟨rfl, Or.inl hgt⟩)
      have hval := C.dec hpos hs' hs
      rw [inflate_flatten, inflate_flatten, flatten_lt_flatten] at hval
      rcases hval with h | ⟨_, h | ⟨h, _⟩⟩
      · exact lt_irrefl _ h
      · exact (not_lt_of_ge (le_of_lt hgt)) h
      · exact (ne_of_lt hgt) h.symm

/-- The gadget representation is precisely equivalent to a genuine permutation partition. -/
theorem inflatedColoring_iff_sourceColoring {n t a b : ℕ} (p : Equiv.Perm (Fin n)) :
    Nonempty (InflatedColoring p t a b) ↔
      Nonempty (SourceColoring (Mraf.inflate p t) a b) := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C.toSource⟩
  · rintro ⟨C⟩
    exact ⟨C.toInflated⟩

end Mraf
