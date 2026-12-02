import TateCanonicalCoefficientBaseChange
import TateLocalizedFiniteAlgebraCompletion

/-!
# The full canonical Tate ring after localizing the arithmetic coefficients
-/

open AlgebraicGeometry
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

/-- The structure of the formal-disk algebra on the actual puncture of the canonical chart. -/
abbrev tateCanonicalFormalPunctureAlgebra (B : Type) [CommRing B]
    [Algebra (PrimeToLevelRing N) B] :
    Algebra B⟦X⟧ (Localization.Away (tateCanonicalFormalParameter N B)) :=
  let := tateCanonicalFormalBaseAlgebra N B
  ((algebraMap (TateCanonicalFormalRing N B) _).comp
    (algebraMap B⟦X⟧ (TateCanonicalFormalRing N B))).toAlgebra

variable (B : Type) [CommRing B] [Algebra (PrimeToLevelRing N) B] (M : Submonoid B)

local notation "Coeff" => PrimeToLevelRing N
local notation "Base" => B⟦X⟧
local notation "LocCoeff" => Localization M
local notation "L" => LocCoeff⟦X⟧
local notation "C₀" => TateCanonicalFormalRing N B
local notation "C₁" => TateCanonicalFormalRing N LocCoeff
local notation "q₀" => tateCanonicalFormalParameter N B
local notation "q₁" => tateCanonicalFormalParameter N LocCoeff
local notation "D" => localizedTateDisc M
local notation "F" => D ⊗[Base] C₀
local notation "s" => algebraMap D F (localizedTateDiscParameter M)
local notation "Complete" => AdicCompletion (Ideal.span {s}) F
local notation "Q₁" => Localization.Away q₁

/-- The base arithmetic structure on a localization of a coefficient algebra. -/
abbrev tateCoefficientLocalizationAlgebra : Algebra Coeff LocCoeff :=
  ((algebraMap B LocCoeff).comp (algebraMap Coeff B)).toAlgebra

local instance : Algebra Coeff LocCoeff := tateCoefficientLocalizationAlgebra N B M
local instance : SMul Coeff LocCoeff := (inferInstance : Algebra Coeff LocCoeff).toSMul
local instance : SMul B LocCoeff := (inferInstance : Algebra B LocCoeff).toSMul
local instance : IsScalarTower Coeff B LocCoeff := IsScalarTower.of_algebraMap_eq' rfl

local instance : Algebra Base C₀ := tateCanonicalFormalBaseAlgebra N B
local instance : Algebra L C₁ := tateCanonicalFormalBaseAlgebra N LocCoeff
local instance : Algebra Base L := tateCoefficientPowerSeriesAlgebra B LocCoeff
local instance : Algebra L Q₁ := tateCanonicalFormalPunctureAlgebra N LocCoeff

private theorem isIntegrallyClosedIn_away_of_ringEquiv {U V : Type*}
    [CommRing U] [CommRing V] (e : U ≃+* V) (u : U) (v : V) (huv : e u = v)
    [IsIntegrallyClosedIn U (Localization.Away u)] : IsIntegrallyClosedIn V (Localization.Away v) := by
  let P := Localization.Away u
  let Q := Localization.Away v
  have hm : (Submonoid.powers u).map e.toMonoidHom = Submonoid.powers v :=
    (Submonoid.map_powers e.toMonoidHom u).trans (congrArg Submonoid.powers huv)
  let f : P ≃+* Q := IsLocalization.ringEquivOfRingEquiv _ _ e hm
  have hf (x : U) : f (algebraMap U P x) = algebraMap V Q (e x) :=
    IsLocalization.ringEquivOfRingEquiv_eq hm x
  have hcomp : f.symm.toRingHom.comp (algebraMap V Q) = (algebraMap U P).comp e.symm.toRingHom := by
    apply RingHom.ext
    intro x
    change f.symm (algebraMap V Q x) = algebraMap U P (e.symm x)
    apply f.injective
    rw [RingEquiv.apply_symm_apply, hf, RingEquiv.apply_symm_apply]
  have hAt (x : V) : f.symm (algebraMap V Q x) = algebraMap U P (e.symm x) :=
    RingHom.congr_fun hcomp x
  obtain ⟨hinj, hClosed⟩ := isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn U P)
  refine isIntegrallyClosedIn_iff.mpr ⟨fun {x y} hxy ↦ ?_, fun {z} hz ↦ ?_⟩
  · apply e.symm.injective
    apply hinj
    rw [← hAt x, ← hAt y, hxy]
  · have hz' := RingHom.IsIntegralElem.map hz f.symm.toRingHom
    rw [hcomp] at hz'
    obtain ⟨x, hx⟩ := hClosed (RingHom.IsIntegralElem.of_comp hz')
    refine ⟨e x, ?_⟩
    rw [← hf, hx]
    exact f.apply_symm_apply z

/-- The actual finite canonical algebra over localized coefficients is the completion of
the coefficient localization of the original canonical formal algebra. The equivalence
takes the completed parameter to the canonical Tate parameter. -/
theorem tateCanonicalFormalRing_equiv_localizedCompletion [IsNoetherianRing B] (hN : 4 ≤ N) :
    ∃ e : Complete ≃+* C₁, e (AdicCompletion.of (Ideal.span {s}) F s) = q₁ := by
  have : Module.Finite Base C₀ := tateCanonicalFormalRing_moduleFinite N B hN
  obtain ⟨d, hd⟩ := localizedFiniteTateAlgebra_completion_equiv M C₀
  obtain ⟨e⟩ := tateCanonicalFormalRing_equiv_coefficientTensor N B LocCoeff hN
  refine ⟨d.trans e.symm.toRingEquiv, ?_⟩
  change e.symm (d (AdicCompletion.of (Ideal.span {s}) F s)) = _
  rw [hd]
  change e.symm (algebraMap L (L ⊗[Base] C₀) PowerSeries.X) = q₁
  rw [AlgEquiv.commutes, tateCanonicalFormalBaseAlgebra_X N LocCoeff]

/-- Integral closure of the original full canonical chart in its puncture survives
coefficient localization followed by completion of the formal disk. -/
theorem tateCanonicalFormalRing_isIntegralClosure_localizedCoefficients
    [IsNoetherianRing B] (hN : 4 ≤ N)
    (hClosed : IsIntegrallyClosedIn C₀ (Localization.Away q₀)) :
    IsIntegralClosure C₁ L Q₁ := by
  have h₀ : IsIntegrallyClosedIn C₀ (Localization.Away (algebraMap Base C₀ PowerSeries.X)) := by
    rw [tateCanonicalFormalBaseAlgebra_X N B]
    exact hClosed
  have : Module.Finite Base C₀ := tateCanonicalFormalRing_moduleFinite N B hN
  have hc := localizedFiniteTateAlgebra_completion_isIntegrallyClosedIn_away M C₀
  obtain ⟨e, he⟩ := tateCanonicalFormalRing_equiv_localizedCompletion N B M hN
  have hh : IsIntegrallyClosedIn C₁ Q₁ :=
    isIntegrallyClosedIn_away_of_ringEquiv e (algebraMap F Complete s) q₁ he
  have : Module.Finite L C₁ := tateCanonicalFormalRing_moduleFinite N LocCoeff hN
  obtain ⟨hinj, hInt⟩ := isIntegrallyClosedIn_iff.mp hh
  have hcomp : algebraMap L Q₁ = (algebraMap C₁ Q₁).comp (algebraMap L C₁) := rfl
  refine ⟨hinj, fun {x} ↦ ⟨?_, ?_⟩⟩
  · intro hx
    change (algebraMap L Q₁).IsIntegralElem x at hx
    rw [hcomp] at hx
    exact hInt (RingHom.IsIntegralElem.of_comp hx)
  · rintro ⟨c, rfl⟩
    have hc' : (algebraMap L C₁).IsIntegralElem c := IsIntegral.of_finite (R := L) c
    change (algebraMap L Q₁).IsIntegralElem _
    rw [hcomp]
    exact RingHom.IsIntegralElem.map hc' _

/-- The actual canonical chart is the integral closure of the actual formal disk
over every localization of the arithmetic cyclotomic coefficient ring. -/
theorem tateCanonicalFormalRing_isIntegralClosure_cyclotomicLocalization
    (P : Submonoid (cyclotomicTateCoefficients N)) (hN : 4 ≤ N) :
    let _ : Algebra (PrimeToLevelRing N) (Localization P) :=
      tateCoefficientLocalizationAlgebra N (cyclotomicTateCoefficients N) P
    let _ := tateCanonicalFormalPunctureAlgebra N (Localization P)
    IsIntegralClosure (TateCanonicalFormalRing N (Localization P)) (Localization P)⟦X⟧
      (Localization.Away (tateCanonicalFormalParameter N (Localization P))) := by
  let B₀ := cyclotomicTateCoefficients N
  let C := TateCanonicalFormalRing N B₀
  let Q := Localization.Away (tateCanonicalFormalParameter N B₀)
  have : IsNoetherianRing B₀ := IsNoetherianRing.of_finite (PrimeToLevelRing N) B₀
  let : Algebra B₀⟦X⟧ C := tateCanonicalFormalBaseAlgebra N B₀
  let : Algebra B₀⟦X⟧ Q := tateCanonicalFormalPunctureAlgebra N B₀
  let : SMul B₀⟦X⟧ Q := (inferInstance : Algebra B₀⟦X⟧ Q).toSMul
  let : SMul C Q := (inferInstance : Algebra C Q).toSMul
  let : SMul B₀⟦X⟧ C := (inferInstance : Algebra B₀⟦X⟧ C).toSMul
  have : IsScalarTower B₀⟦X⟧ C Q := IsScalarTower.of_algebraMap_eq' rfl
  have : IsIntegralClosure C B₀⟦X⟧ Q := tateCanonicalFormalRing_isIntegralClosure_cyclotomic N hN
  have hC : IsIntegrallyClosedIn C Q := IsIntegrallyClosedIn.of_isIntegralClosure (R := B₀⟦X⟧)
  exact tateCanonicalFormalRing_isIntegralClosure_localizedCoefficients N B₀ P hN hC

#print axioms tateCanonicalFormalRing_equiv_localizedCompletion
#print axioms tateCanonicalFormalRing_isIntegralClosure_localizedCoefficients
#print axioms tateCanonicalFormalRing_isIntegralClosure_cyclotomicLocalization

end
end NajmanSupersingular.YOneModel
