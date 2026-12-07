import Mraf.Amplification
import Mraf.Inflation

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
