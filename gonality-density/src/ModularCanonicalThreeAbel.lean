import ModularCanonicalThreeGeometricGonality
import DensityAbelSpecialization

/-!
# The relative Abel immersion for the canonical modular family at three
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization

noncomputable section

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false in
/-- All the geometric field gonality bounds imply a closed immersion of the relative
degree-divisor scheme in the Picard scheme. -/
theorem isClosedImmersion_effectiveDivisorAbelMorphism_of_geometricFieldGonality
    {S C : Scheme.{u}} (f : C ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] [HasPicardScheme f] [IsSeparated (picardScheme f).hom]
    {d : ℕ} {H : Over S} [IsProper H.hom]
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    (hd : ∀ {K : Type u} [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      d < fieldMorphismGonality (pullback.fst g f)) :
    IsClosedImmersion (effectiveDivisorAbelMorphism f r).left := by
  let β := effectiveDivisorAbelMorphism f r
  have : IsProper (β.left ≫ (picardScheme f).hom) :=
    Over.w β ▸ inferInstanceAs (IsProper H.hom)
  have : IsProper β.left := IsProper.of_comp _ (picardScheme f).hom
  apply isClosedImmersion_of_geometricFibres β.left
  intro y
  apply isClosedImmersion_abelGeometricFiber_of_degree_lt_gonality f r y
  let K := geometricResidueField y
  let g : Spec (.of K) ⟶ S := (residueFieldExtension y ≫
    (picardScheme f).left.fromSpecResidueField y) ≫ (picardScheme f).hom
  let p := pullback.snd f g
  let q := pullback.fst g f
  have heq : fieldMorphismGonality q = fieldMorphismGonality p :=
    fieldMorphismGonality_eq_of_isoOver (pullbackSymmetry g f) (pullbackSymmetry_hom_comp_snd g f)
  change d < fieldMorphismGonality p
  exact heq ▸ hd g

/-- Base change of a represented Abel immersion is the Abel immersion for the represented
base-changed divisor scheme. -/
theorem isClosedImmersion_effectiveDivisorAbelMorphism_baseChange
    {S S' C : Scheme.{u}} (f : C ⟶ S) (g : S' ⟶ S)
    [IsProper f] [RelativeDimensionLE 1 f] [HasPicardScheme f]
    {d : ℕ} {H : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    [IsClosedImmersion (effectiveDivisorAbelMorphism f r).left] :
    IsClosedImmersion (effectiveDivisorAbelMorphism (pullback.fst g f)
      (relativeDivisorBaseChangeRepresentableBy f g r)).left := by
  let β := effectiveDivisorAbelMorphism f r
  let μ := picardSchemeBaseChangeIso f g
  have h : IsClosedImmersion ((Over.pullback g).map β).left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left g β).flip
      (inferInstance : IsClosedImmersion β.left)
  have hβ := congrArg Over.Hom.left (effectiveDivisorAbelMorphism_baseChange f g r)
  change (effectiveDivisorAbelMorphism (pullback.fst g f)
    (relativeDivisorBaseChangeRepresentableBy f g r)).left ≫ μ.hom.left =
      ((Over.pullback g).map β).left at hβ
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ μ.hom.left).mp
    (hβ.symm ▸ h)

end GonalityDensity

namespace NajmanSupersingular.YOneModel

local notation "DVR3" => modularThreeDVR
local notation "C₃" => densityModularThreeStructure

local instance (n : ℕ) : IsProper (C₃ n) := (densityModularThreeStructure_good n).2.1
local instance (n : ℕ) : SmoothOfRelativeDimension 1 (C₃ n) := (densityModularThreeStructure_good n).1
local instance (n : ℕ) : GeometricallyIntegral (C₃ n) := (densityModularThreeStructure_good n).2.2

variable (n : ℕ) {d : ℕ} {H : Over (Spec (.of DVR3))}
  [HasPicardScheme (C₃ n)] [IsSeparated (picardScheme (C₃ n)).hom] [IsProper H.hom]
  (r : (relativeEffectiveCartierDegreeSubfunctor (C₃ n) d).toFunctor.RepresentableBy H)

/-- At every level of the tower, the degree-divisor Abel map is a closed immersion over
the entire three-local base at the numerical threshold of the paper. -/
theorem isClosedImmersion_densityModularThreeAbel
    (hd : 96 * d < 684 * (3 * 4 ^ n)) :
    IsClosedImmersion (effectiveDivisorAbelMorphism (C₃ n) r).left :=
  isClosedImmersion_effectiveDivisorAbelMorphism_of_geometricFieldGonality (C₃ n) r
    (fun g ↦ densityModularThree_degree_lt_gonality_of_fieldPoint n d hd g)

/-- The Abel morphism after any base change of the actual three-local modular family is a
closed immersion. This includes the rational and characteristic-three model fibres. -/
theorem isClosedImmersion_densityModularThreeAbel_baseChange
    (hd : 96 * d < 684 * (3 * 4 ^ n)) {S : Scheme} (g : S ⟶ Spec (.of DVR3)) :
    IsClosedImmersion (effectiveDivisorAbelMorphism (pullback.fst g (C₃ n))
      (relativeDivisorBaseChangeRepresentableBy (C₃ n) g r)).left := by
  have : IsClosedImmersion (effectiveDivisorAbelMorphism (C₃ n) r).left :=
    isClosedImmersion_densityModularThreeAbel n r hd
  exact isClosedImmersion_effectiveDivisorAbelMorphism_baseChange (C₃ n) g r

/-- The generic degree-divisor Abel morphism for the actual family over Q. -/
theorem isClosedImmersion_densityModularThreeAbel_generic
    (hd : 96 * d < 684 * (3 * 4 ^ n)) :
    IsClosedImmersion (effectiveDivisorAbelMorphism (densityModularThreeGenericStructure n)
      (relativeDivisorBaseChangeRepresentableBy (C₃ n) densityThreeGenericBase r)).left :=
  isClosedImmersion_densityModularThreeAbel_baseChange n r hd densityThreeGenericBase

/-- The special degree-divisor Abel morphism for the actual family over F₃. -/
theorem isClosedImmersion_densityModularThreeAbel_special
    (hd : 96 * d < 684 * (3 * 4 ^ n)) :
    IsClosedImmersion (effectiveDivisorAbelMorphism (densityModularThreeClosedStructure n)
      (relativeDivisorBaseChangeRepresentableBy (C₃ n) densityThreeClosedBase r)).left :=
  isClosedImmersion_densityModularThreeAbel_baseChange n r hd densityThreeClosedBase

end NajmanSupersingular.YOneModel

#print axioms GonalityDensity.isClosedImmersion_effectiveDivisorAbelMorphism_of_geometricFieldGonality
#print axioms GonalityDensity.isClosedImmersion_effectiveDivisorAbelMorphism_baseChange
#print axioms NajmanSupersingular.YOneModel.isClosedImmersion_densityModularThreeAbel
#print axioms NajmanSupersingular.YOneModel.isClosedImmersion_densityModularThreeAbel_baseChange
#print axioms NajmanSupersingular.YOneModel.isClosedImmersion_densityModularThreeAbel_generic
#print axioms NajmanSupersingular.YOneModel.isClosedImmersion_densityModularThreeAbel_special

end
