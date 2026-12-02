import TateCanonicalInfinityParameter
import TateCanonicalFormalDisk
import TateCanonicalCompletionCoordinates
import TatePrincipalCompletionClosure

/-!
# The arithmetic Tate chart is the integral closure of its puncture

Once the unpunctured canonical model is identified with the completion of the
arithmetic infinity chart, relative integral closedness follows by denominator
clearing. Inverting q therefore retains enough information to recover the
whole arithmetic Tate ring as the integral closure.
-/

open AlgebraicGeometry CategoryTheory Limits
open scoped PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem isIntegrallyClosedIn_of_compatible_equivalences
    {A B S T : Type*} [CommRing A] [CommRing B] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra B T] (e : A ≃+* B) (f : S ≃+* T)
    (h : ∀ a, f (algebraMap A S a) = algebraMap B T (e a))
    [IsIntegrallyClosedIn A S] : IsIntegrallyClosedIn B T := by
  obtain ⟨hι, hcl⟩ := isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn A S›
  have he : f.symm.toRingHom.comp (algebraMap B T) =
      (algebraMap A S).comp e.symm.toRingHom := by
    ext b
    change f.symm (algebraMap B T b) = algebraMap A S (e.symm b)
    apply f.injective
    rw [RingEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply]
  refine isIntegrallyClosedIn_iff.mpr ⟨fun {x y} hxy ↦ ?_, fun {z} hz ↦ ?_⟩
  · apply e.symm.injective
    apply hι
    calc
      algebraMap A S (e.symm x) = f.symm (algebraMap B T x) := (RingHom.congr_fun he x).symm
      _ = f.symm (algebraMap B T y) := congrArg f.symm hxy
      _ = algebraMap A S (e.symm y) := RingHom.congr_fun he y
  · have hz' := RingHom.IsIntegralElem.map hz f.symm.toRingHom
    rw [he] at hz'
    obtain ⟨a, ha⟩ := hcl (RingHom.IsIntegralElem.of_comp hz')
    refine ⟨e a, ?_⟩
    rw [← h, ha]
    exact f.apply_symm_apply z

variable (N : ℕ) [NeZero N]

local notation "TateCoefficients" => PrimeToLevelRing N
local notation "InverseJPolynomial" => infinityPolynomialRing N
local notation "InverseJChartRing" => modularInfinityChartRing N
local notation "t" => modularInfinityParameter N
local notation "InverseJIdeal" => Ideal.span (Set.singleton (t : InverseJChartRing))
local notation "FullTateRing" => TateCanonicalFormalRing N TateCoefficients
local notation "q" => tateCanonicalFormalParameter N TateCoefficients
local notation "PuncturedFullTateRing" => Localization.Away q

/-- An identification with the principal completion, carrying the inverse-j element to a unit
multiple of q, makes the actual arithmetic full Tate model integrally closed inside its puncture. -/
theorem tateCanonicalFormalRing_isIntegrallyClosedIn_puncture_of_completion (hN : 4 ≤ N)
    (hComplete : ∃ e : AdicCompletion InverseJIdeal InverseJChartRing ≃+* FullTateRing, ∃ u : FullTateRingˣ,
      e (AdicCompletion.of InverseJIdeal InverseJChartRing t) = q * (u : FullTateRing)) :
    IsIntegrallyClosedIn FullTateRing PuncturedFullTateRing := by
  have : Module.Finite InverseJPolynomial InverseJChartRing := modularInfinityChartRing_finite N hN
  have : IsNoetherianRing InverseJChartRing := IsNoetherianRing.of_finite InverseJPolynomial InverseJChartRing
  have : IsIntegrallyClosedIn InverseJChartRing (Localization.Away t) :=
    modularInfinityChartRing_isIntegrallyClosedIn_away N hN
  obtain ⟨e, u, hu⟩ := hComplete
  let Complete := AdicCompletion InverseJIdeal InverseJChartRing
  let p : Complete := algebraMap InverseJChartRing Complete t
  let S := Localization.Away p
  have hq : IsLocalization.Away (e p) PuncturedFullTateRing := by
    change IsLocalization.Away (e (AdicCompletion.of InverseJIdeal InverseJChartRing t)) PuncturedFullTateRing
    rw [hu]
    exact IsLocalization.Away.mul_of_isUnit q (u : FullTateRing) (u.isUnit.map (algebraMap FullTateRing PuncturedFullTateRing))
  have hm : (Submonoid.powers p).map e.toMonoidHom = Submonoid.powers (e p) :=
    Submonoid.map_powers e.toMonoidHom p
  let f : S ≃+* PuncturedFullTateRing := IsLocalization.ringEquivOfRingEquiv _ _ e hm
  have : IsIntegrallyClosedIn Complete S := isIntegrallyClosedIn_principalCompletion_away t
    (modularInfinityParameter_mem_nonZeroDivisors N hN)
  exact isIntegrallyClosedIn_of_compatible_equivalences e f
    (IsLocalization.ringEquivOfRingEquiv_eq hm)

local instance tateCanonicalFormalPowerSeriesAlgebra : Algebra TateCoefficients⟦X⟧ FullTateRing :=
  (tateCanonicalFormalStructure N TateCoefficients).sectionsAlgebra ⊤

local instance tateCanonicalFormalPuncturePowerSeriesAlgebra : Algebra TateCoefficients⟦X⟧ PuncturedFullTateRing :=
  ((algebraMap FullTateRing PuncturedFullTateRing).comp (algebraMap TateCoefficients⟦X⟧ FullTateRing)).toAlgebra

/-- The full canonical arithmetic Tate ring is the integral closure of the base formal disk in
its own puncture. This identifies the unpunctured algebra without a separate excellence input. -/
theorem tateCanonicalFormalRing_isIntegralClosure_puncture_of_completion (hN : 4 ≤ N)
    (hComplete : ∃ e : AdicCompletion InverseJIdeal InverseJChartRing ≃+* FullTateRing, ∃ u : FullTateRingˣ,
      e (AdicCompletion.of InverseJIdeal InverseJChartRing t) = q * (u : FullTateRing)) :
    IsIntegralClosure FullTateRing TateCoefficients⟦X⟧ PuncturedFullTateRing := by
  have hi : IsIntegrallyClosedIn FullTateRing PuncturedFullTateRing :=
    tateCanonicalFormalRing_isIntegrallyClosedIn_puncture_of_completion N hN hComplete
  let p := tateCanonicalFormalStructure N TateCoefficients
  have : IsFinite p := tateCanonicalFormalStructure_finite N TateCoefficients hN
  have : IsAffine (tateCanonicalFormalModel N TateCoefficients) := isAffine_of_isAffineHom p
  have hfinite : Module.Finite TateCoefficients⟦X⟧ FullTateRing := by
    apply p.moduleFinite_appTop
    rw [Scheme.Hom.algebraMap_sections]
    exact congrArg (fun a : Γ(Spec (.of TateCoefficients⟦X⟧), ⊤) ⟶ FullTateRing ↦
      ((Scheme.ΓSpecIso (.of TateCoefficients⟦X⟧)).inv ≫ a).hom) (p.app_eq_appLE (U := ⊤)).symm
  obtain ⟨hι, hclosed⟩ := isIntegrallyClosedIn_iff.mp hi
  have hcomp : algebraMap TateCoefficients⟦X⟧ PuncturedFullTateRing =
      (algebraMap FullTateRing PuncturedFullTateRing).comp (algebraMap TateCoefficients⟦X⟧ FullTateRing) := rfl
  refine ⟨hι, fun {x} ↦ ⟨?_, ?_⟩⟩
  · intro hx
    change (algebraMap TateCoefficients⟦X⟧ PuncturedFullTateRing).IsIntegralElem x at hx
    rw [hcomp] at hx
    exact hclosed (RingHom.IsIntegralElem.of_comp hx)
  · rintro ⟨c, rfl⟩
    have hc : (algebraMap TateCoefficients⟦X⟧ FullTateRing).IsIntegralElem c :=
      IsIntegral.of_finite (R := TateCoefficients⟦X⟧) c
    change (algebraMap TateCoefficients⟦X⟧ PuncturedFullTateRing).IsIntegralElem _
    rw [hcomp]
    exact RingHom.IsIntegralElem.map hc _

/-- At arithmetic coefficients the actual full Tate chart is the integral closure of the
formal disk in its actual q-localization. -/
theorem tateCanonicalFormalRing_isIntegralClosure_puncture (hN : 4 ≤ N) :
    IsIntegralClosure FullTateRing TateCoefficients⟦X⟧ PuncturedFullTateRing :=
  tateCanonicalFormalRing_isIntegralClosure_puncture_of_completion N hN
    (tateCanonicalFormalRing_equiv_arithmeticCompletion N hN)

#print axioms tateCanonicalFormalRing_isIntegralClosure_puncture
#print axioms tateCanonicalFormalRing_isIntegrallyClosedIn_puncture_of_completion
#print axioms tateCanonicalFormalRing_isIntegralClosure_puncture_of_completion

end
end NajmanSupersingular.YOneModel
