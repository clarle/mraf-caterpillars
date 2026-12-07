import Mraf.AmplificationDefs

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
