import Mraf.AmplificationDefs
import Mraf.ResourceRank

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
