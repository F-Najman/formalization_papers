import DensityAbelCurveIso
import DensityAbelFamily

/-!
# Represented Picard and Abel morphisms under a curve isomorphism
-/

open CategoryTheory Limits AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private theorem homEquiv_comp_representationIso
    {C : Type u} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w} {X Y T : C}
    (r : P.RepresentableBy X) (s : P.RepresentableBy Y) (a : T ⟶ X) :
    s.homEquiv (a ≫ (r.uniqueUpToIso s).hom) = r.homEquiv a := by
  have hh : (r.uniqueUpToIso s).hom = s.homEquiv.symm (r.homEquiv (𝟙 X)) := rfl
  rw [hh, s.comp_homEquiv_symm, Equiv.apply_symm_apply, ← r.homEquiv_comp, Category.comp_id]

section Picard

variable {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y)
  [HasPicardScheme X.hom] [HasPicardScheme Y.hom]

private abbrev picardSourcePresheafIso :=
  Functor.isoWhiskerRight ((sheafToPresheaf _ _).mapIso (relativePicardFppfSheafSourceIso e))
    (forget AddCommGrpCat)

/-- Pullback of classes along an isomorphism of curves induces the canonical isomorphism
between their full relative Picard schemes. -/
def picardSchemeSourceIso :
    picardScheme Y.hom ≅ picardScheme X.hom :=
  ((picardSchemeRepresentableBy Y.hom).ofIso (picardSourcePresheafIso e)).uniqueUpToIso
    (picardSchemeRepresentableBy X.hom)

theorem picardSchemeSourceIso_homEquiv_comp {T : Over S} (a : T ⟶ picardScheme Y.hom) :
    (picardSchemeRepresentableBy X.hom).homEquiv (a ≫ (picardSchemeSourceIso e).hom) =
      (relativePicardFppfSheafSourceIso e).hom.hom.app (op T)
        ((picardSchemeRepresentableBy Y.hom).homEquiv a) :=
  homEquiv_comp_representationIso ((picardSchemeRepresentableBy Y.hom).ofIso (picardSourcePresheafIso e))
    (picardSchemeRepresentableBy X.hom) a

/-- The represented Picard pullback preserves the group law. -/
theorem isMonHom_picardSchemeSourceIso_hom :
    IsMonHom (picardSchemeSourceIso e).hom := by
  let P := picardScheme Y.hom
  let Q := picardScheme X.hom
  let a := (picardSchemeSourceIso e).hom
  let E := relativePicardFppfSheafSourceIso e
  let r := picardSchemeRepresentableBy X.hom
  have hrepr {T : Over S} (b : T ⟶ P) :
      r.homEquiv (b ≫ a) = E.hom.hom.app (op T) ((picardSchemeRepresentableBy Y.hom).homEquiv b) :=
    picardSchemeSourceIso_homEquiv_comp e b
  have h1 (T : Over S) : (1 : T ⟶ P) ≫ a = 1 := by
    apply r.homEquiv.injective
    rw [hrepr, picardSchemeRepresentableBy_homEquiv_one, picardSchemeRepresentableBy_homEquiv_one,
      map_zero]
  have hmul {T : Over S} (x y : T ⟶ P) : (x * y) ≫ a = (x ≫ a) * (y ≫ a) := by
    apply r.homEquiv.injective
    rw [hrepr, picardSchemeRepresentableBy_homEquiv_mul, map_add,
      picardSchemeRepresentableBy_homEquiv_mul, hrepr, hrepr]
  constructor
  · simpa only [MonObj.one_eq_one] using h1 (𝟙_ (Over S))
  · have h := hmul (fst P P) (snd P P)
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp, Hom.mul_def, ← lift_map, lift_fst_snd,
      Category.id_comp] at h
    exact h

end Picard

section Abel

variable {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y)
  [IsProper X.hom] [IsProper Y.hom] [RelativeDimensionLE 1 X.hom] [RelativeDimensionLE 1 Y.hom]
  {d : ℕ} {Hₓ Hᵧ : Over S}
  (rₓ : (relativeEffectiveCartierDegreeSubfunctor X.hom d).toFunctor.RepresentableBy Hₓ)
  (rᵧ : (relativeEffectiveCartierDegreeSubfunctor Y.hom d).toFunctor.RepresentableBy Hᵧ)

/-- An isomorphism of curves identifies the represented relative degree-divisor schemes. -/
def degreeDivisorSchemeSourceIso : Hᵧ ≅ Hₓ :=
  (rᵧ.ofIso (relativeDivisorSourceIso e d)).uniqueUpToIso rₓ

theorem degreeDivisorSchemeSourceIso_homEquiv_comp {T : Over S} (b : T ⟶ Hᵧ) :
    rₓ.homEquiv (b ≫ (degreeDivisorSchemeSourceIso e rₓ rᵧ).hom) =
      (relativeDivisorSourceIso e d).hom.app (op T) (rᵧ.homEquiv b) :=
  homEquiv_comp_representationIso (rᵧ.ofIso (relativeDivisorSourceIso e d)) rₓ b

variable [HasPicardScheme X.hom] [HasPicardScheme Y.hom]

/-- The actual represented Abel maps commute with the canonical isomorphisms of Picard and
degree-divisor schemes induced by the same curve isomorphism. -/
theorem effectiveDivisorAbelMorphism_sourceIso :
    effectiveDivisorAbelMorphism Y.hom rᵧ ≫ (picardSchemeSourceIso e).hom =
      (degreeDivisorSchemeSourceIso e rₓ rᵧ).hom ≫ effectiveDivisorAbelMorphism X.hom rₓ := by
  apply (picardSchemeRepresentableBy X.hom).homEquiv.injective
  have hy := homEquiv_comp_effectiveDivisorAbelMorphism Y.hom rᵧ (𝟙 Hᵧ)
  rw [Category.id_comp] at hy
  rw [picardSchemeSourceIso_homEquiv_comp, hy, homEquiv_comp_effectiveDivisorAbelMorphism]
  have h := degreeDivisorSchemeSourceIso_homEquiv_comp e rₓ rᵧ (𝟙 Hᵧ)
  rw [Category.id_comp] at h
  rw [h]
  exact effectiveDivisorPicardClass_sourceIso e (rᵧ.homEquiv (𝟙 Hᵧ))

end Abel

#print axioms picardSchemeSourceIso
#print axioms isMonHom_picardSchemeSourceIso_hom
#print axioms degreeDivisorSchemeSourceIso
#print axioms effectiveDivisorAbelMorphism_sourceIso

end
end GonalityDensity
