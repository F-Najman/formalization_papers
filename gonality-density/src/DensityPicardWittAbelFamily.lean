import DensityPicardWittAbelianScheme
import DensityPicardDegreeComponentClosed
import DensityAbelActualFibres

/-!
# Abel morphisms over a geometric Witt DVR

The proper relative Abel morphism commutes with arbitrary field
base change. It is a closed immersion when the divisor degree is
strictly below all geometric fibre gonalities.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open CartesianMonoidalCategory MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The proper relative Abel morphism is a closed immersion if the
degree is strictly below the gonality of the curve at every
algebraically closed field of the base. -/
theorem isClosedImmersion_proper_effectiveDivisorAbelMorphism_of_degree_lt_geometricGonality
    {S C : Scheme.{u}} (f : C ⟶ S)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    [HasPicardScheme f] {d : ℕ} {H : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    [IsProper (effectiveDivisorAbelMorphism f r).left]
    (hgon : ∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ S),
      letI : (pullback f a).Over (Spec (.of K)) := ⟨pullback.snd f a⟩
      letI : IsIntegral (pullback f a) := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd f a)
      d < gonality K (pullback f a).functionField) :
    IsClosedImmersion (effectiveDivisorAbelMorphism f r).left := by
  apply isClosedImmersion_of_geometricFibres
  intro y
  apply isClosedImmersion_abelGeometricFiber_of_degree_lt_gonality f r y
  exact hgon (geometricResidueField y)
    ((residueFieldExtension y ≫ (picardScheme f).left.fromSpecResidueField y) ≫
      (picardScheme f).hom)

section WittAbelFamily

variable (p : ℕ) [Fact p.Prime] {C : Scheme.{0}}
  [C.Over (Spec (.of (geometricWittDVR p)))]
  [IsProper (C ↘ Spec (.of (geometricWittDVR p)))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of (geometricWittDVR p)))]
  [GeometricallyIntegral (C ↘ Spec (.of (geometricWittDVR p)))]
  (π : C ⟶ projectiveLine (geometricWittDVR p)) [IsFinite π]
  [π.IsOver (Spec (.of (geometricWittDVR p)))]

local notation "S" => Spec (CommRingCat.of (geometricWittDVR p))
local notation "f" => C ↘ Spec (CommRingCat.of (geometricWittDVR p))

include π in
set_option backward.isDefEq.respectTransparency false in
/-- The full Picard scheme over the geometric Witt DVR is separated. -/
theorem isSeparated_picardScheme_of_wittVector :
    letI : HasPicardScheme f := hasPicardScheme_of_wittVector p π
    IsSeparated (picardScheme f).hom := by
  let : HasPicardScheme f := hasPicardScheme_of_wittVector p π
  let : HasPicardComponent f 0 := hasPicardComponent_zero_of_wittVector p π
  have : HenselianLocalRing (geometricWittDVR p) := henselianLocalRing_wittVector p _
  have : IsAlgClosed (ResidueField (geometricWittDVR p)) :=
    IsAlgClosed.of_ringEquiv _ _ (wittVectorResidueFieldRingEquiv p _).symm
  obtain ⟨s, hs⟩ := exists_section_of_henselian_algClosedResidue (R := geometricWittDVR p) (C := C)
  let : ∀ d : ℤ, HasPicardComponent f d := fun d ↦ hasPicardComponent_of_section f s hs d
  have : LocallyOfFiniteType (picardComponent f 0).hom :=
    ((isProper_and_geometricallyConnected_picardComponent_zero_of_henselian_algClosedResidue π).1).toLocallyOfFiniteType
  have : IsClosedImmersion η[picardComponent f 0].left :=
    isClosedImmersion_picardComponent_one_of_finite_to_projectiveLine π
  have : IsClosedImmersion (picardComponentι f 0).left :=
    isClosedImmersion_picardComponentι_of_finite_to_projectiveLine π 0
  have hη : η[picardComponent f 0] ≫ picardComponentι f 0 = η[picardScheme f] := by
    apply (picardSchemeRepresentableBy f).homEquiv.injective
    rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
    simpa only [Hom.one_def, toUnit_unit, Category.id_comp] using
      (picardComponentRepresentableBy_homEquiv_one_val f (𝟙_ (Over S))).trans
        (picardSchemeRepresentableBy_homEquiv_one f (𝟙_ (Over S))).symm
  have : IsClosedImmersion η[picardScheme f].left := by
    rw [← hη, Over.comp_left]
    infer_instance
  exact isSeparated_of_isClosedImmersion_one (picardScheme f)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The degree-divisor scheme over the geometric Witt DVR gives a
proper Abel morphism, with its canonical identification after any base change. -/
theorem exists_proper_effectiveDivisorAbelMorphism_of_wittVector (d : ℕ) :
    letI : HasPicardScheme f := hasPicardScheme_of_wittVector p π
    ∃ (H : Over S) (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H),
      IsProper (effectiveDivisorAbelMorphism f r).left ∧
      ∀ {T : Scheme.{0}} (a : T ⟶ S),
        effectiveDivisorAbelMorphism (pullback.fst a f) (relativeDivisorBaseChangeRepresentableBy f a r) ≫
          (picardSchemeBaseChangeIso f a).hom = (Over.pullback a).map (effectiveDivisorAbelMorphism f r) := by
  let : HasPicardScheme f := hasPicardScheme_of_wittVector p π
  have : HenselianLocalRing (geometricWittDVR p) := henselianLocalRing_wittVector p _
  have : IsAlgClosed (ResidueField (geometricWittDVR p)) :=
    IsAlgClosed.of_ringEquiv _ _ (wittVectorResidueFieldRingEquiv p _).symm
  let : HasPicardComponent f 0 := hasPicardComponent_zero_of_wittVector p π
  obtain ⟨s, hs⟩ := exists_section_of_henselian_algClosedResidue (R := geometricWittDVR p) (C := C)
  let : ∀ i : ℤ, HasPicardComponent f i := fun i ↦ hasPicardComponent_of_section f s hs i
  have : IsProper (picardComponent f 0).hom :=
    (isProper_and_geometricallyConnected_picardComponent_zero_of_henselian_algClosedResidue π).1
  obtain ⟨H, ⟨r⟩⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine π d
  refine ⟨H, r, isProper_effectiveDivisorAbelMorphism_of_pointed π s hs d r, ?_⟩
  intro T a
  exact effectiveDivisorAbelMorphism_baseChange f a r

end WittAbelFamily

#print axioms isClosedImmersion_proper_effectiveDivisorAbelMorphism_of_degree_lt_geometricGonality
#print axioms isSeparated_picardScheme_of_wittVector
#print axioms exists_proper_effectiveDivisorAbelMorphism_of_wittVector

end
end GonalityDensity
