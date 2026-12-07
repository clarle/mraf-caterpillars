import Mathlib

/-!
# MRAF on caterpillars: standalone verified source

Generated from the modular project. Lean/mathlib v4.19.0.
The exact permutation amplification theorem is unconditional.
The final caterpillar reduction takes the published upper comparison as the
explicit argument `hcomparison : CaterpillarComparison`. Graph-tree/quartet
equivalence and complexity-theoretic NP-hardness are not formalized here.
Read README.md and AUDIT.md for the precise scope.
-/


-- Module: Mraf.AmplificationDefs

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


-- Module: Mraf.ResourceRank

/-!
# Compressing disjoint color resources along a transitive relation

This is the source-coloring step of the PIMS amplification proof.  Each vertex
owns at least `t` resources, and comparable vertices own disjoint resources.
We construct a strictly increasing rank with fewer than `card β / t` colors.

No chain-decomposition theorem is assumed: a vertex's rank is the cardinality
of the union of all resources at its predecessors (including the vertex itself).
-/

namespace Mraf

open Finset

section ResourceRank

variable {α β : Type*} [Fintype α] [DecidableEq β]

noncomputable def resourcesBelow (R : α → α → Prop) (s : α → Finset β)
    (v : α) : Finset β := by
  classical
  exact (univ.filter (fun w => R w v ∨ w = v)).biUnion s

theorem mem_resourcesBelow (R : α → α → Prop) (s : α → Finset β)
    (v : α) (b : β) :
    b ∈ resourcesBelow R s v ↔ ∃ w, (R w v ∨ w = v) ∧ b ∈ s w := by
  classical
  simp [resourcesBelow]

theorem own_resources_subset (R : α → α → Prop) (s : α → Finset β)
    (v : α) : s v ⊆ resourcesBelow R s v := by
  intro b hb
  exact (mem_resourcesBelow R s v b).2 ⟨v, Or.inr rfl, hb⟩

theorem resourcesBelow_mono (R : α → α → Prop) (htrans : Transitive R)
    (s : α → Finset β) {u v : α} (huv : R u v) :
    resourcesBelow R s u ⊆ resourcesBelow R s v := by
  intro b hb
  obtain ⟨w, hw, hwb⟩ := (mem_resourcesBelow R s u b).1 hb
  refine (mem_resourcesBelow R s v b).2 ⟨w, Or.inl ?_, hwb⟩
  rcases hw with hw | rfl
  · exact htrans hw huv
  · exact huv

theorem resourcesBelow_disjoint (R : α → α → Prop) (htrans : Transitive R)
    (s : α → Finset β)
    (hdisj : ∀ {u v}, R u v → Disjoint (s u) (s v))
    {u v : α} (huv : R u v) :
    Disjoint (resourcesBelow R s u) (s v) := by
  classical
  apply Finset.disjoint_left.2
  intro b hb hvs
  obtain ⟨w, hw, hws⟩ := (mem_resourcesBelow R s u b).1 hb
  have hwv : R w v := by
    rcases hw with hw | rfl
    · exact htrans hw huv
    · exact huv
  exact Finset.disjoint_left.1 (hdisj hwv) hws hvs

theorem resourcesBelow_growth (R : α → α → Prop) (htrans : Transitive R)
    (s : α → Finset β) (t : ℕ)
    (hsize : ∀ v, t ≤ (s v).card)
    (hdisj : ∀ {u v}, R u v → Disjoint (s u) (s v))
    {u v : α} (huv : R u v) :
    (resourcesBelow R s u).card + t ≤ (resourcesBelow R s v).card := by
  have hs : resourcesBelow R s u ∪ s v ⊆ resourcesBelow R s v :=
    union_subset (resourcesBelow_mono R htrans s huv) (own_resources_subset R s v)
  have hc := card_le_card hs
  rw [card_union_of_disjoint (resourcesBelow_disjoint R htrans s hdisj huv)] at hc
  exact (Nat.add_le_add_left (hsize v) _).trans hc

/-- Disjoint resources yield a coloring increasing on every edge of `R`.

The color type is exactly `Fin (card β / t)`, so this statement includes the
global bound as well as proper coloring. Empty vertex types are allowed.
-/
theorem resource_coloring [Fintype β] (R : α → α → Prop) (htrans : Transitive R)
    (s : α → Finset β) (t : ℕ) (ht : 0 < t)
    (hsize : ∀ v, t ≤ (s v).card)
    (hdisj : ∀ {u v}, R u v → Disjoint (s u) (s v)) :
    ∃ c : α → Fin (Fintype.card β / t),
      ∀ {u v}, R u v → c u < c v := by
  classical
  let r : α → ℕ := fun v => (resourcesBelow R s v).card
  have hr_lower (v : α) : t ≤ r v :=
    (hsize v).trans (card_le_card (own_resources_subset R s v))
  have hr_upper (v : α) : r v ≤ Fintype.card β := card_le_univ _
  have hquot_pos (v : α) : 0 < r v / t := Nat.div_pos (hr_lower v) ht
  have hquot_bound (v : α) : r v / t ≤ Fintype.card β / t :=
    Nat.div_le_div_right (hr_upper v)
  let c : α → Fin (Fintype.card β / t) := fun v =>
    ⟨r v / t - 1, by have := hquot_pos v; have := hquot_bound v; omega⟩
  refine ⟨c, ?_⟩
  intro u v huv
  have hg : r u + t ≤ r v := resourcesBelow_growth R htrans s t hsize hdisj huv
  have hq := Nat.div_le_div_right (c := t) hg
  rw [Nat.add_div_right _ ht] at hq
  have hp := hquot_pos u
  change r u / t - 1 < r v / t - 1
  omega

end ResourceRank

end Mraf


-- Module: Mraf.Amplification

namespace Mraf

/-- Increasing color identifiers which occur in a particular gadget. -/
noncomputable def InflatedColoring.incSupport {n t a b : ℕ} {p : Fin n → Fin n}
    (C : InflatedColoring p t a b) (i : Fin n) : Finset (Fin a) := by
  classical
  exact Finset.univ.filter (fun c => ∃ r s, C.color i r s = Sum.inl c)

/-- Decreasing color identifiers which occur in a particular gadget. -/
noncomputable def InflatedColoring.decSupport {n t a b : ℕ} {p : Fin n → Fin n}
    (C : InflatedColoring p t a b) (i : Fin n) : Finset (Fin b) := by
  classical
  exact Finset.univ.filter (fun c => ∃ r s, C.color i r s = Sum.inr c)

@[simp] theorem InflatedColoring.mem_incSupport {n t a b : ℕ} {p : Fin n → Fin n}
    (C : InflatedColoring p t a b) (i : Fin n) (c : Fin a) :
    c ∈ C.incSupport i ↔ ∃ r s, C.color i r s = Sum.inl c := by
  classical
  simp [incSupport]

@[simp] theorem InflatedColoring.mem_decSupport {n t a b : ℕ} {p : Fin n → Fin n}
    (C : InflatedColoring p t a b) (i : Fin n) (c : Fin b) :
    c ∈ C.decSupport i ↔ ∃ r s, C.color i r s = Sum.inr c := by
  classical
  simp [decSupport]

/-- The local grid dichotomy. It counts colors actually meeting the gadget,
not the total number of colors available. -/
theorem InflatedColoring.local_dichotomy {n t a b : ℕ} {p : Fin n → Fin n}
    (C : InflatedColoring p t a b) (i : Fin n) :
    t ≤ (C.incSupport i).card ∨ t ≤ (C.decSupport i).card := by
  classical
  by_cases ha : t ≤ (C.incSupport i).card
  · exact Or.inl ha
  right
  have blue : ∀ r : Fin t, ∃ s : Fin t, ∃ c : Fin b,
      C.color i r s = Sum.inr c := by
    intro r
    by_contra h
    have reds : ∀ s : Fin t, ∃ c : Fin a, C.color i r s = Sum.inl c := by
      intro s
      cases hc : C.color i r s with
      | inl c => exact ⟨c, rfl⟩
      | inr c => exact False.elim (h ⟨s, c, hc⟩)
    choose f hf using reds
    let g : Fin t → {c // c ∈ C.incSupport i} :=
      fun s => ⟨f s, (C.mem_incSupport i (f s)).2 ⟨r, s, hf s⟩⟩
    have hg : Function.Injective g := by
      intro s s' hss
      have hff : f s = f s' := congrArg Subtype.val hss
      exact C.inc_row (hf s) (by simpa [hff] using hf s')
    have hcard := Fintype.card_le_of_injective g hg
    have hcontra : t ≤ (C.incSupport i).card := by simpa only [Fintype.card_fin, Fintype.card_coe] using hcard
    exact ha hcontra
  choose pos col hcol using blue
  let f : Fin t → {c // c ∈ C.decSupport i} :=
    fun r => ⟨col r, (C.mem_decSupport i (col r)).2 ⟨r, pos r, hcol r⟩⟩
  have hf : Function.Injective f := by
    intro r r' hrr
    have hcc : col r = col r' := congrArg Subtype.val hrr
    exact C.dec_rows (hcol r) (by simpa [hcc] using hcol r')
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

/-- Inverted source entries cannot share any increasing color. -/
theorem InflatedColoring.incSupport_disjoint {n t a b : ℕ} {p : Fin n → Fin n}
    (C : InflatedColoring p t a b) {i j : Fin n}
    (hij : i < j) (hp : p j < p i) :
    Disjoint (C.incSupport i) (C.incSupport j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro c hi hj
  obtain ⟨r, s, hrs⟩ := (C.mem_incSupport i c).1 hi
  obtain ⟨r', s', hrs'⟩ := (C.mem_incSupport j c).1 hj
  exact (not_lt_of_gt hp) (C.inc_between hij hrs hrs')

/-- Noninverted source entries cannot share any decreasing color. -/
theorem InflatedColoring.decSupport_disjoint {n t a b : ℕ} {p : Fin n → Fin n}
    (C : InflatedColoring p t a b) {i j : Fin n}
    (hij : i < j) (hp : p i < p j) :
    Disjoint (C.decSupport i) (C.decSupport j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro c hi hj
  obtain ⟨r, s, hrs⟩ := (C.mem_decSupport i c).1 hi
  obtain ⟨r', s', hrs'⟩ := (C.mem_decSupport j c).1 hj
  exact (not_lt_of_gt hp) (C.dec_between hij hrs hrs')

/-- Lift a source coloring: use a column for an increasing color, and a row
for a decreasing color. This uses exactly a*t and b*t available colors. -/
def SourceColoring.inflate {n a b : ℕ} {p : Fin n → Fin n}
    (C : SourceColoring p a b) (t : ℕ) : InflatedColoring p t (a*t) (b*t) where
  color i r s := match C.color i with
    | Sum.inl c => Sum.inl (finProdFinEquiv (c, s))
    | Sum.inr c => Sum.inr (finProdFinEquiv (c, r))
  inc_between := by
    intro i j r s r' s' c hij hi hj
    cases hci : C.color i with
    | inr d => simp [hci] at hi
    | inl d =>
      cases hcj : C.color j with
      | inr e => simp [hcj] at hj
      | inl e =>
        simp only [hci, Sum.inl.injEq] at hi
        simp only [hcj, Sum.inl.injEq] at hj
        have hde : d = e := congrArg Prod.fst (finProdFinEquiv.injective (hi.trans hj.symm))
        exact C.inc hij hci (by simpa [hde] using hcj)
  dec_between := by
    intro i j r s r' s' c hij hi hj
    cases hci : C.color i with
    | inl d => simp [hci] at hi
    | inr d =>
      cases hcj : C.color j with
      | inl e => simp [hcj] at hj
      | inr e =>
        simp only [hci, Sum.inr.injEq] at hi
        simp only [hcj, Sum.inr.injEq] at hj
        have hde : d = e := congrArg Prod.fst (finProdFinEquiv.injective (hi.trans hj.symm))
        exact C.dec hij hci (by simpa [hde] using hcj)
  inc_row := by
    intro i r s s' c hi hj
    cases hci : C.color i with
    | inr d => simp [hci] at hi
    | inl d =>
      simp only [hci, Sum.inl.injEq] at hi hj
      exact congrArg Prod.snd (finProdFinEquiv.injective (hi.trans hj.symm))
  dec_rows := by
    intro i r r' s s' c hi hj
    cases hci : C.color i with
    | inl d => simp [hci] at hi
    | inr d =>
      simp only [hci, Sum.inr.injEq] at hi hj
      exact congrArg Prod.snd (finProdFinEquiv.injective (hi.trans hj.symm))

/-- Recover a source coloring from any coloring of the inflated permutation.
This is the lower bound in the amplification theorem. -/
theorem InflatedColoring.recover {n t a b : ℕ} {p : Fin n → Fin n}
    (C : InflatedColoring p t a b) (hp : Function.Injective p) (ht : 0 < t) :
    Nonempty (SourceColoring p (a/t) (b/t)) := by
  classical
  let X := {i : Fin n // t ≤ (C.incSupport i).card}
  let Y := {i : Fin n // ¬t ≤ (C.incSupport i).card}
  let RX : X → X → Prop := fun i j => i.val < j.val ∧ p j.val < p i.val
  let RY : Y → Y → Prop := fun i j => i.val < j.val ∧ p i.val < p j.val
  have htx : Transitive RX := by
    intro i j k hij hjk
    exact ⟨lt_trans hij.1 hjk.1, lt_trans hjk.2 hij.2⟩
  have hty : Transitive RY := by
    intro i j k hij hjk
    exact ⟨lt_trans hij.1 hjk.1, lt_trans hij.2 hjk.2⟩
  have hsx : ∀ i : X, t ≤ (C.incSupport i.val).card := fun i => i.property
  have hsy : ∀ i : Y, t ≤ (C.decSupport i.val).card := by
    intro i
    exact (C.local_dichotomy i.val).resolve_left i.property
  have hdx : ∀ {i j : X}, RX i j → Disjoint (C.incSupport i.val) (C.incSupport j.val) := by
    intro i j hij
    exact C.incSupport_disjoint hij.1 hij.2
  have hdy : ∀ {i j : Y}, RY i j → Disjoint (C.decSupport i.val) (C.decSupport j.val) := by
    intro i j hij
    exact C.decSupport_disjoint hij.1 hij.2
  have hex : ∃ f : X → Fin (a/t), ∀ {i j}, RX i j → f i < f j := by
    have H := resource_coloring RX htx (fun i : X => C.incSupport i.val) t ht hsx hdx
    rw [Fintype.card_fin] at H
    exact H
  have hey : ∃ g : Y → Fin (b/t), ∀ {i j}, RY i j → g i < g j := by
    have H := resource_coloring RY hty (fun i : Y => C.decSupport i.val) t ht hsy hdy
    rw [Fintype.card_fin] at H
    exact H
  obtain ⟨f, hf⟩ := hex
  obtain ⟨g, hg⟩ := hey
  let col : Fin n → Fin (a/t) ⊕ Fin (b/t) := fun i =>
    if hi : t ≤ (C.incSupport i).card then Sum.inl (f ⟨i, hi⟩)
    else Sum.inr (g ⟨i, hi⟩)
  refine ⟨{color := col, inc := ?_, dec := ?_}⟩
  · intro i j c hij hi hj
    by_cases hix : t ≤ (C.incSupport i).card
    · by_cases hjx : t ≤ (C.incSupport j).card
      · have hfi : f ⟨i,hix⟩ = c := by simpa [col, hix] using hi
        have hfj : f ⟨j,hjx⟩ = c := by simpa [col, hjx] using hj
        rcases lt_trichotomy (p i) (p j) with hlt | heq | hgt
        · exact hlt
        · exact False.elim ((ne_of_lt hij) (hp heq))
        · have hlt := hf (i := ⟨i,hix⟩) (j := ⟨j,hjx⟩) ⟨hij,hgt⟩
          exact False.elim ((ne_of_lt hlt) (hfi.trans hfj.symm))
      · simp [col, hjx] at hj
    · simp [col, hix] at hi
  · intro i j c hij hi hj
    by_cases hix : t ≤ (C.incSupport i).card
    · simp [col, hix] at hi
    · by_cases hjx : t ≤ (C.incSupport j).card
      · simp [col, hjx] at hj
      · have hgi : g ⟨i,hix⟩ = c := by simpa [col, hix] using hi
        have hgj : g ⟨j,hjx⟩ = c := by simpa [col, hjx] using hj
        rcases lt_trichotomy (p i) (p j) with hlt | heq | hgt
        · have hlt' := hg (i := ⟨i,hix⟩) (j := ⟨j,hjx⟩) ⟨hij,hlt⟩
          exact False.elim ((ne_of_lt hlt') (hgi.trans hgj.symm))
        · exact False.elim ((ne_of_lt hij) (hp heq))
        · exact hgt

end Mraf


-- Module: Mraf.Inflation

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


-- Module: Mraf.Optimum

/-!
# Optima of monotone partitions and exact amplification

The two optima in this file minimize the total number of increasing and
decreasing colors. The coloring definitions allow unused colors, but a minimum
cannot profit from them. The existence witnesses are explicit singleton
colorings and their grid inflations.
-/

namespace Mraf

/-- Give every source position its own increasing color. -/
def SourceColoring.singletons {n : ℕ} (p : Fin n → Fin n) :
    SourceColoring p n 0 where
  color := Sum.inl
  inc := by
    intro i j c hij hi hj
    have h : i = j := (Sum.inl.inj hi).trans (Sum.inl.inj hj).symm
    subst j
    exact False.elim ((lt_irrefl i) hij)
  dec := by
    intro i j c hij hi
    cases hi

/-- A source sequence has an oriented monotone coloring with total budget `k`. -/
def SourceFeasible {n : ℕ} (p : Fin n → Fin n) (k : ℕ) : Prop :=
  ∃ a b, a + b = k ∧ Nonempty (SourceColoring p a b)

/-- A square-grid inflation has an oriented monotone coloring with budget `k`. -/
def InflatedFeasible {n : ℕ} (p : Fin n → Fin n) (t k : ℕ) : Prop :=
  ∃ a b, a + b = k ∧ Nonempty (InflatedColoring p t a b)

theorem source_feasible_exists {n : ℕ} (p : Fin n → Fin n) :
    ∃ k, SourceFeasible p k :=
  ⟨n, n, 0, by omega, ⟨SourceColoring.singletons p⟩⟩

theorem inflated_feasible_exists {n : ℕ} (p : Fin n → Fin n) (t : ℕ) :
    ∃ k, InflatedFeasible p t k :=
  ⟨n * t, n * t, 0 * t, by omega,
    ⟨(SourceColoring.singletons p).inflate t⟩⟩

/-- The minimum total monotone-color budget of the source sequence. -/
noncomputable def sourceOpt {n : ℕ} (p : Fin n → Fin n) : ℕ := by
  classical
  exact Nat.find (source_feasible_exists p)

/-- The minimum total monotone-color budget of its square-grid inflation. -/
noncomputable def inflatedOpt {n : ℕ} (p : Fin n → Fin n) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (inflated_feasible_exists p t)

theorem sourceOpt_spec {n : ℕ} (p : Fin n → Fin n) :
    SourceFeasible p (sourceOpt p) := by
  classical
  exact Nat.find_spec (source_feasible_exists p)

theorem inflatedOpt_spec {n : ℕ} (p : Fin n → Fin n) (t : ℕ) :
    InflatedFeasible p t (inflatedOpt p t) := by
  classical
  exact Nat.find_spec (inflated_feasible_exists p t)

theorem sourceOpt_le {n a b : ℕ} {p : Fin n → Fin n}
    (c : SourceColoring p a b) : sourceOpt p ≤ a + b := by
  classical
  exact Nat.find_min' (source_feasible_exists p) ⟨a, b, rfl, ⟨c⟩⟩

theorem inflatedOpt_le {n t a b : ℕ} {p : Fin n → Fin n}
    (c : InflatedColoring p t a b) : inflatedOpt p t ≤ a + b := by
  classical
  exact Nat.find_min' (inflated_feasible_exists p t) ⟨a, b, rfl, ⟨c⟩⟩

/-- The numerical source optimum agrees with existence of a coloring within a
given total budget. -/
theorem sourceOpt_le_iff {n k : ℕ} {p : Fin n → Fin n} :
    sourceOpt p ≤ k ↔
      ∃ a b, a + b ≤ k ∧ Nonempty (SourceColoring p a b) := by
  constructor
  · intro h
    obtain ⟨a, b, hab, hc⟩ := sourceOpt_spec p
    exact ⟨a, b, by omega, hc⟩
  · rintro ⟨a, b, hab, ⟨c⟩⟩
    exact le_trans (sourceOpt_le c) hab

/-- The numerical inflated optimum agrees with the corresponding budget
decision problem. -/
theorem inflatedOpt_le_iff {n t k : ℕ} {p : Fin n → Fin n} :
    inflatedOpt p t ≤ k ↔
      ∃ a b, a + b ≤ k ∧ Nonempty (InflatedColoring p t a b) := by
  constructor
  · intro h
    obtain ⟨a, b, hab, hc⟩ := inflatedOpt_spec p t
    exact ⟨a, b, by omega, hc⟩
  · rintro ⟨a, b, hab, ⟨c⟩⟩
    exact le_trans (inflatedOpt_le c) hab

/-- Every sequence has a partition into at most its number of positions. -/
theorem sourceOpt_le_length {n : ℕ} (p : Fin n → Fin n) : sourceOpt p ≤ n := by
  simpa only [Nat.add_zero] using sourceOpt_le (SourceColoring.singletons p)

/-- Exact amplification of the minimum number of monotone subsequences.

Injectivity says that the source sequence is a permutation. Since the source
and target are both `Fin n`, no separate surjectivity premise is needed.
The coloring transformations are proved in `Mraf.Amplification`; they are not
assumed by this theorem.
-/
theorem exact_amplification {n t : ℕ} {p : Fin n → Fin n}
    (hp : Function.Injective p) (ht : 0 < t) :
    inflatedOpt p t = t * sourceOpt p := by
  apply le_antisymm
  · obtain ⟨a, b, hab, ⟨c⟩⟩ := sourceOpt_spec p
    have h := inflatedOpt_le (c.inflate t)
    rw [← Nat.add_mul, hab, Nat.mul_comm] at h
    exact h
  · obtain ⟨a, b, hab, ⟨c⟩⟩ := inflatedOpt_spec p t
    obtain ⟨d⟩ := c.recover hp ht
    have h := sourceOpt_le d
    have hmul := Nat.mul_le_mul_left t h
    have ha := Nat.mul_div_le a t
    have hb := Nat.mul_div_le b t
    rw [Nat.mul_add] at hmul
    omega

/-- The grid optimum equals the ordinary monotone-partition optimum of the
explicit inflated permutation. -/
theorem inflatedOpt_eq_sourceOpt {n : ℕ} (p : Equiv.Perm (Fin n)) (t : ℕ) :
    inflatedOpt p t = sourceOpt (inflate p t) := by
  apply le_antisymm
  · obtain ⟨a, b, hab, ⟨c⟩⟩ := sourceOpt_spec (inflate p t)
    simpa only [hab] using inflatedOpt_le c.toInflated
  · obtain ⟨a, b, hab, ⟨c⟩⟩ := inflatedOpt_spec p t
    simpa only [hab] using sourceOpt_le c.toSource

/-- Exact amplification for the explicitly constructed permutation itself:
`P(pi[H_t]) = t * P(pi)`. No combinatorial premises are assumed. -/
theorem permutation_amplification {n t : ℕ} (p : Equiv.Perm (Fin n))
    (ht : 0 < t) :
    sourceOpt (inflate p t) = t * sourceOpt p := by
  rw [← inflatedOpt_eq_sourceOpt p t]
  exact exact_amplification p.injective ht

end Mraf


-- Module: Mraf.Caterpillar

/-!
# A concrete quartet formulation of agreement on two caterpillar orders

The taxa are the positions `Fin n`. Their orders along the two caterpillars
are the identity order and the order of their values under `p`.
For `a < b < c < d`, the identity caterpillar displays the split `ab | cd`.
The other order displays the same split exactly when the two pairs occupy
disjoint ordered intervals. The definition below requires this for every
monochromatic quartet; classes of size at most three agree vacuously.

This file formalizes that *quartet specification*. It does not formalize
graph-theoretic trees, degree-two suppression, or the theorem identifying
quartet agreement with isomorphism of induced binary trees.
-/

namespace Mraf

/-- The quartet split `ab | cd` is unchanged by the second ordering. -/
def SameQuartetSplit {n : ℕ} (p : Fin n → Fin n) (a b c d : Fin n) : Prop :=
  (p a < p c ∧ p a < p d ∧ p b < p c ∧ p b < p d) ∨
  (p c < p a ∧ p d < p a ∧ p c < p b ∧ p d < p b)

/-- A partition of the taxa into at most `k` quartet-agreeing classes.
Unused colors are allowed. -/
structure QuartetColoring {n : ℕ} (p : Fin n → Fin n) (k : ℕ) where
  color : Fin n → Fin k
  agrees : ∀ {a b c d : Fin n}, a < b → b < c → c < d →
    color a = color b → color a = color c → color a = color d →
      SameQuartetSplit p a b c d

/-- Every increasing or decreasing class preserves all quartet splits. -/
def SourceColoring.toQuartet {n a b : ℕ} {p : Fin n → Fin n}
    (C : SourceColoring p a b) : QuartetColoring p (a + b) where
  color i := finSumFinEquiv (C.color i)
  agrees := by
    intro i j k l hij hjk hkl hcij hcik hcil
    have heij := finSumFinEquiv.injective hcij
    have heik := finSumFinEquiv.injective hcik
    have heil := finSumFinEquiv.injective hcil
    have hik := lt_trans hij hjk
    have hil := lt_trans hik hkl
    have hjl := lt_trans hjk hkl
    cases hci : C.color i with
    | inl q =>
      have hcj : C.color j = Sum.inl q := heij.symm.trans hci
      have hck : C.color k = Sum.inl q := heik.symm.trans hci
      have hcl : C.color l = Sum.inl q := heil.symm.trans hci
      exact Or.inl ⟨C.inc hik hci hck, C.inc hil hci hcl,
        C.inc hjk hcj hck, C.inc hjl hcj hcl⟩
    | inr q =>
      have hcj : C.color j = Sum.inr q := heij.symm.trans hci
      have hck : C.color k = Sum.inr q := heik.symm.trans hci
      have hcl : C.color l = Sum.inr q := heil.symm.trans hci
      exact Or.inr ⟨C.dec hik hci hck, C.dec hil hci hcl,
        C.dec hjk hcj hck, C.dec hjl hcj hcl⟩

/-- Singleton classes always form a quartet agreement partition. -/
def singletonQuartetColoring {n : ℕ} (p : Fin n → Fin n) : QuartetColoring p n where
  color i := i
  agrees := by
    intro a b c d hab hbc hcd heq _ _
    exact False.elim ((ne_of_lt hab) heq)

theorem quartet_exists {n : ℕ} (p : Fin n → Fin n) :
    ∃ k, Nonempty (QuartetColoring p k) :=
  ⟨n, ⟨singletonQuartetColoring p⟩⟩

/-- Minimum number of colors satisfying the caterpillar quartet specification. -/
noncomputable def quartetMraf {n : ℕ} (p : Fin n → Fin n) : ℕ := by
  classical
  exact Nat.find (quartet_exists p)

theorem quartetMraf_spec {n : ℕ} (p : Fin n → Fin n) :
    Nonempty (QuartetColoring p (quartetMraf p)) := by
  classical
  exact Nat.find_spec (quartet_exists p)

theorem quartetMraf_le {n k : ℕ} {p : Fin n → Fin n}
    (h : Nonempty (QuartetColoring p k)) : quartetMraf p ≤ k := by
  classical
  exact Nat.find_min' (quartet_exists p) h

theorem quartetMraf_le_length {n : ℕ} (p : Fin n → Fin n) :
    quartetMraf p ≤ n :=
  quartetMraf_le ⟨singletonQuartetColoring p⟩

end Mraf


-- Module: Mraf.Gap

/-!
# Arithmetic of the MRAF caterpillar gap reduction

This file proves only arithmetic. The parameters `p` and `m` are arbitrary
natural numbers. Instantiating them with permutation and caterpillar optima
requires separately proved combinatorial comparison and amplification lemmas.

The squared comparison used below is the exact integer form of
`t * p ≤ m + 2 * sqrt (2 * m)` when `m ≤ t * p`.
-/

namespace Mraf

/-- Converts the real square-root comparison from the MRAF paper into the
integer inequality used by this file. This does not assert that particular
tree or permutation optima satisfy that comparison. -/
theorem squared_error_of_sqrt_bound {q m : ℕ} (hmq : m ≤ q)
    (hbound : (q : ℝ) ≤ (m : ℝ) + 2 * Real.sqrt (2 * (m : ℝ))) :
    (q - m) ^ 2 ≤ 8 * m := by
  have hdiff : ((q - m : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 * (m : ℝ)) := by
    rw [Nat.cast_sub hmq]
    linarith
  have hsq : (((q - m : ℕ) : ℝ)) ^ 2 ≤
      (2 * Real.sqrt (2 * (m : ℝ))) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hdiff
  have hsqrt : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hreal : (((q - m : ℕ) : ℝ)) ^ 2 ≤ 8 * (m : ℝ) := by
    nlinarith
  exact_mod_cast hreal

/-- Any multiplier whose square exceeds the comparison error at the threshold
separates the two decision problems. -/
theorem gap_reduction_of_separation {p m k t : ℕ}
    (hm : m ≤ t * p)
    (herror : (t * p - m) ^ 2 ≤ 8 * m)
    (hsep : 8 * (t * k) < t ^ 2) :
    p ≤ k ↔ m ≤ t * k := by
  constructor
  · intro hp
    exact le_trans hm (Nat.mul_le_mul_left t hp)
  · intro hmk
    by_contra hp
    have hkp : k + 1 ≤ p := by omega
    have hmul := Nat.mul_le_mul_left t hkp
    have hsub := Nat.sub_add_cancel hm
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    have hgap : t ≤ t * p - m := by omega
    have hsq : t ^ 2 ≤ (t * p - m) ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hgap hgap
    have he : 8 * m ≤ 8 * (t * k) := Nat.mul_le_mul_left 8 hmk
    omega

/-- The explicit multiplier in the proposed reduction has the required gap. -/
theorem multiplier_separation (k : ℕ) :
    8 * ((8 * k + 1) * k) < (8 * k + 1) ^ 2 := by
  nlinarith

/-- Decision equivalence at the amplified threshold, with no restriction on
`k` (including `k = 0`). -/
theorem gap_reduction {p m k : ℕ}
    (hm : m ≤ (8 * k + 1) * p)
    (herror : ((8 * k + 1) * p - m) ^ 2 ≤ 8 * m) :
    p ≤ k ↔ m ≤ (8 * k + 1) * k := by
  exact gap_reduction_of_separation hm herror (multiplier_separation k)

/-- At multiplier `8*n+1`, the additive error is strictly smaller than one
multiplier whenever the source optimum is at most `n`. -/
theorem rounding_interval {p m n : ℕ} (hp : p ≤ n)
    (hm : m ≤ (8 * n + 1) * p)
    (herror : ((8 * n + 1) * p - m) ^ 2 ≤ 8 * m) :
    m ≤ (8 * n + 1) * p ∧
      (8 * n + 1) * p < m + (8 * n + 1) := by
  refine ⟨hm, ?_⟩
  have hmn : m ≤ (8 * n + 1) * n :=
    le_trans hm (Nat.mul_le_mul_left _ hp)
  have hsep := multiplier_separation n
  have he := Nat.mul_le_mul_left 8 hmn
  by_contra h
  have hsub := Nat.sub_add_cancel hm
  have hgap : 8 * n + 1 ≤ (8 * n + 1) * p - m := by omega
  have hsq : (8 * n + 1) ^ 2 ≤ ((8 * n + 1) * p - m) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hgap hgap
  omega

/-- Integer ceiling recovery of the source optimum from the amplified optimum.
This formulation also handles the empty instance `n = 0`. -/
theorem exact_recovery {p m n : ℕ} (hp : p ≤ n)
    (hm : m ≤ (8 * n + 1) * p)
    (herror : ((8 * n + 1) * p - m) ^ 2 ≤ 8 * m) :
    p = (m + (8 * n + 1) - 1) / (8 * n + 1) := by
  have hinterval := rounding_interval hp hm herror
  have ht : 0 < 8 * n + 1 := by omega
  apply Eq.symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm p]
    omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p]
    omega

/-- A concrete cubic bound on the number of leaves of either output tree.
No lower bound on `k` is needed; `n ≥ 1` and `k ≤ n` suffice. -/
theorem output_leaf_bound {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    n * (8 * k + 1) ^ 2 ≤ 81 * n ^ 3 := by
  have hbase : 8 * k + 1 ≤ 9 * n := by omega
  have hsq : (8 * k + 1) ^ 2 ≤ (9 * n) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hbase hbase
  have hmul := Nat.mul_le_mul_left n hsq
  nlinarith

end Mraf


-- Module: Mraf.Reduction

/-!
# The caterpillar reduction, with its external comparison premise exposed

The new amplification theorem is proved unconditionally in `Mraf.Optimum`.
The lower comparison (quartet optimum ≤ PIMS optimum) is proved here.
The upper square-root comparison is the explicitly named premise
`CaterpillarComparison`; it is Lemma 5 of the cited paper, interpreted for
the quartet specification. It is NOT postulated as a Lean axiom.

The final result below checks preservation of the YES/NO answer and a cubic
bound on the output length. It does NOT assert a fully formalized theorem
about Turing-machine polynomial time or NP-hardness.
-/

namespace Mraf

/-- The easy half of the comparison is proved from actual colorings. -/
theorem quartetMraf_le_sourceOpt {n : ℕ} (p : Fin n → Fin n) :
    quartetMraf p ≤ sourceOpt p := by
  obtain ⟨a, b, hab, ⟨C⟩⟩ := sourceOpt_spec p
  have h := quartetMraf_le ⟨C.toQuartet⟩
  simpa only [hab] using h

/-- External mathematical input: the paper's upper comparison, stated for
the concrete quartet-defined caterpillar optimum. This is a proposition,
not an axiom, and must be supplied to the conditional reduction theorems. -/
def CaterpillarComparison : Prop :=
  ∀ {n : ℕ} (p : Equiv.Perm (Fin n)),
    (sourceOpt p : ℝ) ≤ (quartetMraf p : ℝ) +
      2 * Real.sqrt (2 * (quartetMraf p : ℝ))

/-- A pointwise form of reduction correctness: only the comparison at the
one constructed target instance is needed. -/
theorem caterpillar_reduction_correct_of_bound {n : ℕ}
    (p : Equiv.Perm (Fin n)) (k : ℕ)
    (hbound : (sourceOpt (inflate p (8 * k + 1)) : ℝ) ≤
      (quartetMraf (inflate p (8 * k + 1)) : ℝ) +
        2 * Real.sqrt (2 * (quartetMraf (inflate p (8 * k + 1)) : ℝ))) :
    sourceOpt p ≤ k ↔
      quartetMraf (inflate p (8 * k + 1)) ≤ (8 * k + 1) * k := by
  have hm := quartetMraf_le_sourceOpt (inflate p (8 * k + 1))
  have hs := squared_error_of_sqrt_bound hm hbound
  have hamp := permutation_amplification p (t := 8 * k + 1) (by omega)
  rw [hamp] at hm hs
  exact gap_reduction hm hs

/-- The proposed decision reduction, conditional only on the explicitly
named upper comparison (among its mathematical combinatorial inputs). -/
theorem caterpillar_reduction_correct (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    sourceOpt p ≤ k ↔
      quartetMraf (inflate p (8 * k + 1)) ≤ (8 * k + 1) * k :=
  caterpillar_reduction_correct_of_bound p k (hcomparison _)

/-- One-call exact recovery of the PIMS optimum from the quartet optimum,
under the same explicit published comparison premise. -/
theorem caterpillar_exact_recovery (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) :
    sourceOpt p =
      (quartetMraf (inflate p (8 * n + 1)) + (8 * n + 1) - 1) /
        (8 * n + 1) := by
  have hm := quartetMraf_le_sourceOpt (inflate p (8 * n + 1))
  have hs := squared_error_of_sqrt_bound hm (hcomparison _)
  have hamp := permutation_amplification p (t := 8 * n + 1) (by omega)
  rw [hamp] at hm hs
  exact exact_recovery (sourceOpt_le_length p) hm hs

/-- A concrete permutation-and-budget decision instance. -/
structure Instance where
  size : ℕ
  permutation : Equiv.Perm (Fin size)
  budget : ℕ

def PimsYes (I : Instance) : Prop := sourceOpt I.permutation ≤ I.budget

def QuartetYes (I : Instance) : Prop := quartetMraf I.permutation ≤ I.budget

/-- The explicit many-one map at the level of finite permutation objects.
No optimum is evaluated to construct the output. -/
def reduction (I : Instance) : Instance where
  size := I.size * ((8 * I.budget + 1) * (8 * I.budget + 1))
  permutation := inflate I.permutation (8 * I.budget + 1)
  budget := (8 * I.budget + 1) * I.budget

theorem reduction_preserves_answer (hcomparison : CaterpillarComparison)
    (I : Instance) : PimsYes I ↔ QuartetYes (reduction I) :=
  caterpillar_reduction_correct hcomparison I.permutation I.budget

/-- A cubic *output-length* bound for normalized instances. A bound on output
length alone is not a formal polynomial-running-time proof. -/
theorem reduction_size_bound (I : Instance) (hn : 1 ≤ I.size)
    (hk : I.budget ≤ I.size) :
    (reduction I).size ≤ 81 * I.size ^ 3 := by
  simpa only [reduction, pow_two] using output_leaf_bound hn hk

/-- Positive normalized budgets produce at least 81 taxa, so the reduction's
nontrivial instances avoid exceptional small-tree conventions. -/
theorem reduction_size_at_least_81 (I : Instance) (hk : 1 ≤ I.budget)
    (hkn : I.budget ≤ I.size) : 81 ≤ (reduction I).size := by
  have hn : 1 ≤ I.size := hk.trans hkn
  have ht : 9 ≤ 8 * I.budget + 1 := by omega
  have hs : 81 ≤ (8 * I.budget + 1) * (8 * I.budget + 1) :=
    Nat.mul_le_mul ht ht
  have hmul := Nat.mul_le_mul_right ((8 * I.budget + 1) * (8 * I.budget + 1)) hn
  change 81 ≤ I.size * ((8 * I.budget + 1) * (8 * I.budget + 1))
  simp only [Nat.one_mul] at hmul
  exact hs.trans hmul

end Mraf


-- Module: Mraf.Uniform

/-!
# The uniform multiplier used in the manuscript

The original development used `8*k+1` in its decision reduction.  This
module proves the simpler manuscript variant `t = 32*n`: its discrepancy is
at most `t/2`, and its output size is independent of the input threshold.

As in `Mraf.Reduction`, the upper caterpillar comparison is an explicit
theorem premise, not an axiom.  This file does not formalize NP-hardness.
-/

namespace Mraf

/-- The numerical discrepancy is at most half the uniform multiplier. -/
theorem uniform_half_step_arithmetic {p m n : ℕ}
    (hp : p ≤ n) (hm : m ≤ (32 * n) * p)
    (herror : ((32 * n) * p - m) ^ 2 ≤ 8 * m) :
    m ≤ (32 * n) * p ∧ (32 * n) * p ≤ m + 16 * n := by
  refine ⟨hm, ?_⟩
  have hmn : m ≤ (32 * n) * n :=
    hm.trans (Nat.mul_le_mul_left (32 * n) hp)
  have hd : (32 * n) * p - m ≤ 16 * n := by
    by_contra h
    have hlarge : 16 * n + 1 ≤ (32 * n) * p - m := by omega
    have hsq := Nat.mul_le_mul hlarge hlarge
    nlinarith [herror]
  have hsub := Nat.sub_add_cancel hm
  omega

/-- The paper's half-step interval for the concrete quartet objective. -/
theorem uniform_half_step (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) :
    quartetMraf (inflate p (32 * n)) ≤ (32 * n) * sourceOpt p ∧
      (32 * n) * sourceOpt p ≤ quartetMraf (inflate p (32 * n)) + 16 * n := by
  have hm := quartetMraf_le_sourceOpt (inflate p (32 * n))
  have hs := squared_error_of_sqrt_bound hm (hcomparison _)
  have hamp := permutation_amplification (t := 32 * n) p (by omega)
  rw [hamp] at hm hs
  exact uniform_half_step_arithmetic (sourceOpt_le_length p) hm hs

/-- A short generic ceiling argument from a half-step interval. -/
theorem uniform_rounding_arithmetic {p m n : ℕ} (hn : 0 < n)
    (hm : m ≤ (32 * n) * p)
    (hhalf : (32 * n) * p ≤ m + 16 * n) :
    p = (m + 32 * n - 1) / (32 * n) := by
  have ht : 0 < 32 * n := by omega
  have hstrict : (32 * n) * p < m + 32 * n := by omega
  apply Eq.symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm p]
    omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p]
    omega

/-- Exact optimization recovery with the uniform multiplier `32*n`. -/
theorem uniform_exact_recovery (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) :
    sourceOpt p =
      (quartetMraf (inflate p (32 * n)) + 32 * n - 1) / (32 * n) := by
  obtain ⟨hm, hhalf⟩ := uniform_half_step hcomparison p hn
  exact uniform_rounding_arithmetic hn hm hhalf

/-- Decision correctness for every natural threshold, with no `k ≤ n`
normalization hypothesis. -/
theorem uniform_reduction_correct (hcomparison : CaterpillarComparison)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) (k : ℕ) :
    sourceOpt p ≤ k ↔ quartetMraf (inflate p (32 * n)) ≤ (32 * n) * k := by
  obtain ⟨hm, hhalf⟩ := uniform_half_step hcomparison p hn
  constructor
  · intro hp
    exact hm.trans (Nat.mul_le_mul_left (32 * n) hp)
  · intro hmk
    by_contra hp
    have hkp : k + 1 ≤ sourceOpt p := by omega
    have hmul := Nat.mul_le_mul_left (32 * n) hkp
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- The explicit finite-object reduction used in the manuscript. -/
def uniformReduction (I : Instance) : Instance where
  size := I.size * ((32 * I.size) * (32 * I.size))
  permutation := inflate I.permutation (32 * I.size)
  budget := (32 * I.size) * I.budget

theorem uniformReduction_preserves_answer (hcomparison : CaterpillarComparison)
    (I : Instance) (hn : 0 < I.size) :
    PimsYes I ↔ QuartetYes (uniformReduction I) :=
  uniform_reduction_correct hcomparison I.permutation hn I.budget

/-- Exact output leaf count, independent of the supplied threshold.
This is an output-size theorem, not a formal running-time theorem. -/
theorem uniformReduction_size (I : Instance) :
    (uniformReduction I).size = 1024 * I.size ^ 3 := by
  change I.size * ((32 * I.size) * (32 * I.size)) = 1024 * I.size ^ 3
  ring

end Mraf


-- Module: Mraf.Example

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
