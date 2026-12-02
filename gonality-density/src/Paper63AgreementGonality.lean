import Theorem11GeometricGonality
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-! # Lemma 3.1 for the entire geometric agreement locus -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization

namespace Paper63
noncomputable section
universe u

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
local notation "g" => Spec.algebraMap k K
local notation "C" => pullback f g
local notation "c" => pullback.snd f g

/-- All geometric points of the curve at which the two maps agree. -/
def geometricAgreementPoints (F τ : C ⟶ C) : Set (Spec (.of K) ⟶ C) :=
  {x | x ≫ c = 𝟙 _ ∧ x ≫ F = x ≫ τ}

/-- Lemma 3.1. Extended cardinality counts the entire set and asserts its finiteness. -/
theorem lemma31 (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) (he : Nat.card k = p ^ e) (hpos : 0 < e)
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c) :
    (geometricAgreementPoints f (baseChangedFrobenius g e he f) τ).encard ≤
      ((p ^ e + 1) * fieldMorphismGonality c : ℕ) := by
  classical
  let S := geometricAgreementPoints f (baseChangedFrobenius g e he f) τ
  let b := (p ^ e + 1) * fieldMorphismGonality c
  change S.encard ≤ (b : ℕ∞)
  by_contra! h
  have hs : ((b + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    simpa only [Nat.cast_add, Nat.cast_one] using (ENat.natCast_add_one_le_iff.mpr h)
  obtain ⟨x, hx, hi⟩ := (Set.le_encard_iff_exists_fin_injective S (b+1)).mp hs
  have hdistinct (i j : Fin (b+1)) (hij : i ≠ j) :
      x i (closedPoint K) ≠ x j (closedPoint K) := by
    intro ht
    have := isIso_residueFieldMap_of_section (hx i).1 (closedPoint K)
    exact hij (hi (hom_ext_of_isIso_residueFieldMap ((hx i).1.trans (hx j).1.symm) ht))
  have hb := Theorem11.geometric_agreement_gonality f p e he hpos Finset.univ x
    (fun i ↦ (hx i).1) (fun i _ j _ ↦ hdistinct i j) τ hτ (fun i _ ↦ (hx i).2.symm)
  simp only [Finset.card_univ, Fintype.card_fin] at hb
  exact Nat.not_succ_le_self b hb

end
end Paper63

#print axioms Paper63.lemma31
