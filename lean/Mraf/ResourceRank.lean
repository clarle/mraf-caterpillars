import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Init
import Mathlib.Tactic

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
