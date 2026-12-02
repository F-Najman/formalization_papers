import DensityPicardActualModularThree
import DensityPicardStrictHenselFiniteStage

/-!
# The modular Jacobian over the strict Henselization at three

The canonical modular model over the arithmetic DVR gives its full
Picard scheme and degree-zero Jacobian after strict Henselization.
The underlying Jacobian scheme has a model at an étale neighbourhood.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme NajmanSupersingular.YOneModel

namespace GonalityDensity

noncomputable section

local notation "R" => modularThreeDVR
local notation "κ" => ResidueField modularThreeDVR
local notation "Geom" => AlgebraicClosure (ResidueField modularThreeDVR)

private instance : PerfectField κ := PerfectField.of_ringEquiv modularThreeResidueFieldIso.symm

/-- The strict Henselization of the arithmetic DVR at three. -/
abbrev modularThreeStrictHenselDVR := StrictHenselization.algebra R Geom

local notation "B" => modularThreeStrictHenselDVR
local notation "S" => Spec (CommRingCat.of modularThreeStrictHenselDVR)
local notation "v" => Spec.algebraMap modularThreeDVR modularThreeStrictHenselDVR

private instance : IsLocalHom (algebraMap modularThreeDVR Geom) := by
  rw [IsScalarTower.algebraMap_eq modularThreeDVR κ Geom]
  infer_instance

/-- The strict Henselization at three is a discrete valuation ring. -/
theorem modularThreeStrictHenselDVR_isDiscreteValuationRing :
    IsDiscreteValuationRing B := by
  infer_instance

/-- The strict Henselization is faithfully flat over the arithmetic DVR. -/
theorem modularThreeStrictHenselBase_flat_surjective : Flat v ∧ Surjective v := by
  have : Module.FaithfullyFlat R B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨inferInstance, inferInstance⟩

/-- The actual normalized modular model over the strict Henselization. -/
abbrev densityModularStrictHenselModel (k : ℕ) := pullback v (densityModularThreeStructure k)

abbrev densityModularStrictHenselStructure (k : ℕ) :
    densityModularStrictHenselModel k ⟶ S := pullback.fst _ _

private theorem densityModularStrictHenselStructure_good (k : ℕ) :
    IsProper (densityModularStrictHenselStructure k) ∧
      SmoothOfRelativeDimension 1 (densityModularStrictHenselStructure k) ∧
      GeometricallyIntegral (densityModularStrictHenselStructure k) := by
  obtain ⟨hs, hp, hi⟩ := densityModularThreeStructure_good k
  have h := (IsPullback.of_hasPullback v (densityModularThreeStructure k)).flip
  exact ⟨MorphismProperty.of_isPullback h hp, MorphismProperty.of_isPullback h hs,
    MorphismProperty.of_isPullback h hi⟩

private instance (k : ℕ) : IsProper (densityModularStrictHenselStructure k) :=
  (densityModularStrictHenselStructure_good k).1
private instance (k : ℕ) : SmoothOfRelativeDimension 1 (densityModularStrictHenselStructure k) :=
  (densityModularStrictHenselStructure_good k).2.1
private instance (k : ℕ) : GeometricallyIntegral (densityModularStrictHenselStructure k) :=
  (densityModularStrictHenselStructure_good k).2.2

set_option backward.isDefEq.respectTransparency false in
/-- The actual modular family over the strict Henselization has its
full Picard scheme and its degree-zero abelian scheme. -/
theorem exists_densityModularStrictHenselJacobian (k : ℕ) :
    HasPicardScheme (densityModularStrictHenselStructure k) ∧
      ∃ A : AbelianScheme S, Nonempty
       ((relativePicardDegreeFppfSubfunctor (densityModularStrictHenselStructure k) 0).toFunctor.RepresentableBy
         A.toOver) := by
  let : (densityModularThreeModel k).Over (Spec (.of R)) := ⟨densityModularThreeStructure k⟩
  obtain ⟨j, hj, hjo⟩ := densityModularThree_exists_finite_map k
  have : IsProper (pullback.fst v (densityModularThreeModel k ↘ Spec (.of R))) :=
    (densityModularStrictHenselStructure_good k).1
  have : SmoothOfRelativeDimension 1 (pullback.fst v (densityModularThreeModel k ↘ Spec (.of R))) :=
    (densityModularStrictHenselStructure_good k).2.1
  have : GeometricallyIntegral (pullback.fst v (densityModularThreeModel k ↘ Spec (.of R))) :=
    (densityModularStrictHenselStructure_good k).2.2
  exact exists_picardScheme_and_picardComponentZeroAbelianScheme_over_strictHenselization
    (Ω := Geom) j

set_option backward.isDefEq.respectTransparency false in
/-- The actual geometric modular Jacobian as a scheme descends to an
affine étale neighbourhood of the arithmetic DVR. -/
theorem exists_densityModularStrictHenselJacobian_at_etaleStage (k : ℕ) :
    ∃ (A : AbelianScheme S)
      (_ : (relativePicardDegreeFppfSubfunctor (densityModularStrictHenselStructure k) 0).toFunctor.RepresentableBy
        A.toOver)
      (T : Type) (_ : CommRing T) (_ : Algebra R T) (_ : Algebra.Etale R T)
      (g : T →ₐ[R] B)
      (Y : Scheme) (q : Y ⟶ Spec (.of T)) (_ : LocallyOfFinitePresentation q)
      (_ : QuasiCompact q) (_ : QuasiSeparated q) (a : A.toScheme ⟶ Y),
      IsPullback a A.toOver.hom q (Spec.map (CommRingCat.ofHom g.toRingHom)) := by
  obtain ⟨A, ⟨r⟩⟩ := (exists_densityModularStrictHenselJacobian k).2
  obtain ⟨T, _, _, hEt, g, Y, q, hq, hqc, hqs, a, ha⟩ :=
    exists_isPullback_at_strictHenselization_etaleStage R Geom A.toOver.hom
  exact ⟨A, r, T, inferInstance, inferInstance, hEt, g, Y, q, hq, hqc, hqs, a, ha⟩

#print axioms exists_densityModularStrictHenselJacobian
#print axioms exists_densityModularStrictHenselJacobian_at_etaleStage
#print axioms modularThreeStrictHenselDVR_isDiscreteValuationRing
#print axioms modularThreeStrictHenselBase_flat_surjective

end
end GonalityDensity
