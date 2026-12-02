import Theorem12OpenSpecializationSchemeDescent
import Theorem12ArithmeticFullOpenComponents

/-! # Comparing generic gonalities across a finite extension of traits -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti
open Theorem12.OpenSpecialization
namespace Theorem12
noncomputable section
universe u

/-- Gonality of an integral scalar extension, with its scalar structure fixed by the projection. -/
abbrev fibreGonality {R : Type u} [CommRing R] (k : Type u) [Field k] [Algebra R k]
    {X : Scheme.{u}} (a : X ⟶ Spec (.of R)) [IsIntegral (genericFiber R k a).left] : ℕ :=
  letI : (genericFiber R k a).left.Over (Spec (.of k)) := ⟨(genericFiber R k a).hom⟩
  gonality k (genericFiber R k a).left.functionField

private theorem eq_of_fibreIso {R S k : Type u} [CommRing R] [CommRing S] [Field k]
    [Algebra R k] [Algebra S k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of R)) (b : Y ⟶ Spec (.of S))
    [IsIntegral (genericFiber R k a).left] [IsIntegral (genericFiber S k b).left]
    (e : (genericFiber S k b).left ≅ (genericFiber R k a).left)
    (he : e.hom ≫ (genericFiber R k a).hom = (genericFiber S k b).hom) :
    fibreGonality k a = fibreGonality k b := by
  let _ : (genericFiber R k a).left.Over (Spec (.of k)) := ⟨(genericFiber R k a).hom⟩
  let _ : (genericFiber S k b).left.Over (Spec (.of k)) := ⟨(genericFiber S k b).hom⟩
  let _ : e.hom.IsOver (Spec (.of k)) := ⟨he⟩
  exact (AlgEquiv.ofRingEquiv (f := e.hom.functionFieldEquiv) (e.hom.functionFieldMap_algebraMap k)).gonality_eq

variable {R S K L : Type u} [CommRing R] [CommRing S] [Field K] [Field L]
  [Algebra R K] [Algebra R S] [Algebra R L] [Algebra K L] [Algebra S L]
  [IsScalarTower R K L] [IsScalarTower R S L]
  {X : Scheme.{u}} (a : X ⟶ Spec (.of R))

/-- The generic fibres of both base changes are the same curve over L. -/
def genericComparisonIso :
    (genericFiber S L (genericFiber R S a).hom).left ≅
      (genericFiber K L (genericFiber R K a).hom).left :=
  genericFiberTowerIso R S L a ≪≫ (genericFiberTowerIso R K L a).symm

@[reassoc]
theorem genericComparisonIso_over :
    (genericComparisonIso (S := S) (K := K) (L := L) a).hom ≫ (genericFiber K L (genericFiber R K a).hom).hom =
      (genericFiber S L (genericFiber R S a).hom).hom := by
  simp [genericComparisonIso]

theorem fibreGonality_genericComparison
    [IsIntegral (genericFiber S L (genericFiber R S a).hom).left]
    [IsIntegral (genericFiber K L (genericFiber R K a).hom).left] :
    fibreGonality L (genericFiber R K a).hom = fibreGonality L (genericFiber R S a).hom :=
  eq_of_fibreIso _ _ (genericComparisonIso a) (genericComparisonIso_over a)

section Fractions
variable {B : Type u} [CommRing B] [IsDomain B] (F : Type u) [Field F] [Algebra B F]
  [IsFractionRing B F] {Y : Scheme.{u}} (b : Y ⟶ Spec (.of B))

/-- Changing the chosen fraction field of the trait preserves integrality and gonality. -/
theorem fibreGonality_fractionRing [IsIntegral (genericFiber B F b).left] :
    ∃ h : IsIntegral (genericFiber B (FractionRing B) b).left,
      @fibreGonality _ _ (FractionRing B) _ _ _ b h = fibreGonality F b := by
  let σ := FractionRing.algEquiv B F
  let _ := σ.symm.toRingHom.toAlgebra
  have : IsScalarTower B F (FractionRing B) := .of_algebraMap_eq fun r ↦ (σ.symm.commutes r).symm
  let β := CommRingCat.ofHom (algebraMap F (FractionRing B))
  have : IsIso β := (ConcreteCategory.isIso_iff_bijective _).mpr σ.symm.bijective
  have : IsIso (Spec.algebraMap F (FractionRing B)) :=
    inferInstanceAs (IsIso (Scheme.Spec.map β.op))
  let t := (genericFiber B F b).hom
  let e := genericFiberTowerIso B F (FractionRing B) b
  have : IsIso (genericFiberι F (FractionRing B) t) := inferInstanceAs (IsIso (pullback.fst t (Spec.algebraMap F (FractionRing B))))
  have : IsIntegral (genericFiber F (FractionRing B) t).left :=
    IsIntegral.of_isIso (inv (genericFiberι F (FractionRing B) t))
  have h : IsIntegral (pullback b (Spec.algebraMap B (FractionRing B))) := IsIntegral.of_isIso e.hom
  have : IsIntegral (pullback b (Spec.algebraMap B F)) := ‹IsIntegral (genericFiber B F b).left›
  refine ⟨h, gonality_eq_of_fibres_of_fieldEquiv b _ _ σ.toRingEquiv ?_⟩
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap B (FractionRing B))) = Spec.map (CommRingCat.ofHom (algebraMap B F))
  rw [← Spec.map_comp, Spec.map_inj]
  ext r
  exact σ.commutes r

end Fractions
#print axioms fibreGonality_genericComparison
#print axioms fibreGonality_fractionRing
end
end Theorem12
