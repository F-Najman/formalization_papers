import Lemma42ArithmeticStatement

/-! # The finite kernel and marked Cartier divisor family on the original residue curve -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (IsLocalRing.ResidueField R)]
  {C : Scheme.{u}} (p : C ⟶ Spec (.of R))
  [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]

local notation "Rₕ" => henselTraitRing R
local notation "κₕ" => IsLocalRing.ResidueField (henselTraitRing R)
local notation "κ" => IsLocalRing.ResidueField R
local notation "s₀" => Spec.algebraMap R κ
local notation "s₀ₕ" => Spec.algebraMap Rₕ κₕ
local notation "pₕ" => pullback.fst (Spec.algebraMap R Rₕ) p
local notation "q₀" => pullback.fst s₀ p
local notation "q₀ₕ" => pullback.fst s₀ₕ pₕ
local notation "t" => Iso.hom (henselResidueSpecIso R)

attribute [local instance] domain_hensel dvr_hensel perfect_residue_hensel
  henselDegree henselFull henselClosedNeutral hasPicardComponent_baseChange_degree
  originalSpecialDegree originalSpecialFull specialHenselFull
  originalSpecialWrappedFull scalarSpecialWrappedFull originalSpecialWrappedProper
  originalSpecialWrappedDim originalSpecialWrappedSmooth originalSpecialWrappedIntegral
  originalSpecialWrappedDegree

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The finite kernel and the actual Abel factorization survive passage to the
original closed fibre. -/
theorem arithmeticResidueReduction_of_marked
    (d : ℕ) {B : Grp (Over (Spec (.of κₕ)))} (i : B ⟶ Grp.mk (picardComponent q₀ₕ 0))
    (x : 𝟙_ (Over (Spec (.of κₕ))) ⟶ picardComponent q₀ₕ (d : ℤ))
    (hd : d < geometricGonality q₀) (hfin : IsFinite (kernel i).X.hom)
    (hw : ∃ w : B.X ⟶ (Over.pullback s₀ₕ).obj (goodDivisorScheme pₕ d),
      w ≫ baseChangedAbel pₕ s₀ₕ (d := d) (H := goodDivisorScheme pₕ d)
        (goodDivisorRepresentative pₕ d) = translatedJacobianMap q₀ₕ i x) :
    ArithmeticResidueReduction p d i x := by
  let X := Over.mk q₀
  have : IsClosedImmersion (picardComponentι X.hom 0).left :=
    (arithmeticFibrePicardModels p (k := κ)).closed 0
  have : IsOpenImmersion (picardComponentι X.hom 0).left :=
    (arithmeticFibrePicardModels p (k := κ)).openImmersion 0
  have : ConnectedSpace (picardComponent X.hom 0).left :=
    (arithmeticFibrePicardModels p (k := κ)).connected
  obtain ⟨hCl, hOp⟩ := henselized_picardComponentFibreClopen p s₀ₕ 0
  have hProps := (goodCurve_picard_models pₕ).choose_spec.choose_spec
  have : IsSeparated (picardScheme pₕ).hom := hProps.1
  have : GeometricallyConnected (picardComponent pₕ 0).hom := hProps.2.2.2
  have : GeometricallyConnected (picardComponent q₀ₕ 0).hom := by
    let eJ := jacobianFibreIso pₕ s₀ₕ
    have he : IsIso eJ.hom.hom.hom.left := (Grp.forget _ ⋙ Over.forget _).map_isIso eJ.hom
    rw [← Over.w eJ.hom.hom.hom]
    let j₀ := pullback.snd (picardComponent pₕ 0).hom s₀ₕ
    have hJ : GeometricallyConnected j₀ :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback (picardComponent pₕ 0).hom s₀ₕ) inferInstance
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyConnected)
      eJ.hom.hom.hom.left j₀).mpr hJ
  have hd' : d < geometricGonality q₀ₕ := (henselSpecial_geometricGonality_eq R p).symm ▸ hd
  have : IsProper (goodDivisorScheme pₕ d).hom := (exists_divisor_representative_goodModel pₕ d).choose_spec.1
  let rH := relativeDivisorBaseChangeRepresentableBy pₕ s₀ₕ (d := d) (H := goodDivisorScheme pₕ d)
    (goodDivisorRepresentative pₕ d)
  have : IsClosedImmersion (effectiveDivisorAbelMorphism q₀ₕ rH).left :=
    isClosedImmersion_baseChangedAbel pₕ s₀ₕ (d := d) (H := goodDivisorScheme pₕ d)
      (goodDivisorRepresentative pₕ d) hd'
  exact transportedResidueReduction_of_marked q₀ₕ t (X := Over.mk q₀) (henselSpecialCurveIso R p).symm
    (d := d) (H₀ := arithmeticDivisorScheme p (k := κ) d)
    (H := (Over.pullback s₀ₕ).obj (goodDivisorScheme pₕ d))
    (arithmeticDivisorRepresentative p (k := κ) d) rH (B := B) i x hfin hw

end
end Lemma42

#print axioms Lemma42.arithmeticResidueReduction_of_marked
