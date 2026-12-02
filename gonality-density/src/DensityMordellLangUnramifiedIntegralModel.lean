import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Unramified.Localization
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.NumberField.Basic

/-! # Unramifiedness from a localized integral model -/

namespace GonalityDensity

open IsDedekindDomain NumberField

noncomputable section

section IntegralClosure

variable {D R O B L : Type*} [CommRing D] [CommRing R] [CommRing O] [CommRing B] [CommRing L]
  [Algebra D R] [Algebra D O] [Algebra D B] [Algebra D L] [Algebra R B] [Algebra R L]
  [Algebra O L] [Algebra B L]
  [IsScalarTower D R B] [IsScalarTower D R L] [IsScalarTower D O L]
  [IsScalarTower D B L] [IsScalarTower R B L]
  [IsIntegralClosure O D L] [IsIntegralClosure B R L]

omit [Algebra D O] [IsScalarTower D O L] in
include D in
private theorem model_isIntegral (x : O) : IsIntegral R (algebraMap O L x) :=
  ((IsIntegralClosure.isIntegral_iff (A := O) (R := D)).mpr ⟨x, rfl⟩).tower_top

private def integralModelMap : O →+* B where
  toFun x := IsIntegralClosure.mk' B _ (model_isIntegral (D := D) (R := R) (L := L) x)
  map_one' := by
    apply IsIntegralClosure.algebraMap_injective B R L
    simp only [IsIntegralClosure.algebraMap_mk', map_one]
  map_zero' := by
    apply IsIntegralClosure.algebraMap_injective B R L
    simp only [IsIntegralClosure.algebraMap_mk', map_zero]
  map_mul' x y := by
    apply IsIntegralClosure.algebraMap_injective B R L
    simp only [IsIntegralClosure.algebraMap_mk', map_mul]
  map_add' x y := by
    apply IsIntegralClosure.algebraMap_injective B R L
    simp only [IsIntegralClosure.algebraMap_mk', map_add]

omit [IsScalarTower R B L] in
include L in
/-- If the integral closure of a localized base in a field is formally unramified, then
the original integral closure is unramified at every prime disjoint from the localization. -/
theorem isUnramifiedAt_of_localized_integralModel (M : Submonoid D) [IsLocalization M R]
    [Algebra.FormallyUnramified R B] (q : Ideal O) [q.IsPrime]
    (hq : Disjoint (M : Set D) (q.under D : Set D)) : Algebra.IsUnramifiedAt D q := by
  let a : O →+* B := integralModelMap (D := D) (R := R) (L := L)
  let : Algebra O B := a.toAlgebra
  have hmap (x : O) : algebraMap B L (algebraMap O B x) = algebraMap O L x :=
    IsIntegralClosure.algebraMap_mk' B (algebraMap O L x) (model_isIntegral (D := D) (R := R) (O := O) (L := L) x)
  have hOBL : IsScalarTower O B L := IsScalarTower.of_algebraMap_eq fun x ↦ (hmap x).symm
  have hDOB : IsScalarTower D O B := IsScalarTower.of_algebraMap_eq fun x ↦
    IsIntegralClosure.algebraMap_injective B R L (by
      rw [hmap, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
  let N := Algebra.algebraMapSubmonoid O M
  have hloc : IsLocalization N B := TauCeti.isLocalization_algebraMapSubmonoid_of_isIntegralClosure
    (Rₘ := R) (L := L)
  have hdisj : Disjoint (N : Set O) (q : Set O) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ hz
    exact Set.disjoint_left.mp hq hx hz
  let Q := q.map (algebraMap O B)
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint N B q inferInstance hdisj
  have hQq : Q.under O = q :=
    IsLocalization.under_map_of_isPrime_disjoint N B inferInstance hdisj
  have hU := (Algebra.formallyUnramified_iff_forall.mp ‹Algebra.FormallyUnramified R B›)
    (⟨Q, hQ⟩ : PrimeSpectrum B)
  have hUnram := (Algebra.isUnramifiedAt_localization_iff (S := O) (Rₘ := R) M Q).mp hU
  convert hUnram using 1
  exact hQq.symm

end IntegralClosure

section NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A finite étale normal domain over the DVR at a finite place gives an unramified number-field
extension when its fraction field is the given field. -/
theorem isUnramifiedIn_of_etale_integralModel (v : HeightOneSpectrum (𝓞 K))
    (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Localization.AtPrime v.asIdeal) B] [Module.Finite (Localization.AtPrime v.asIdeal) B]
    [Algebra.Etale (Localization.AtPrime v.asIdeal) B]
    [Algebra B L] [IsFractionRing B L]
    [Algebra (Localization.AtPrime v.asIdeal) L]
    [IsScalarTower (𝓞 K) (Localization.AtPrime v.asIdeal) L]
    [IsScalarTower (Localization.AtPrime v.asIdeal) B L] :
    Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  let R := Localization.AtPrime v.asIdeal
  let : Algebra (𝓞 K) B := ((algebraMap R B).comp (algebraMap (𝓞 K) R)).toAlgebra
  have hRB : IsScalarTower (𝓞 K) R B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let hBL : IsScalarTower (𝓞 K) B L := IsScalarTower.to₁₃₄ (𝓞 K) R B L
  have hIC : IsIntegralClosure B R L := IsIntegralClosure.of_isIntegrallyClosed B R L
  intro q hq hl
  apply isUnramifiedAt_of_localized_integralModel (R := R) (B := B) (L := L) v.asIdeal.primeCompl q
  rw [← hl.1]
  exact Set.disjoint_left.mpr fun _ hx hy ↦ hx hy

end NumberField

#print axioms isUnramifiedAt_of_localized_integralModel
#print axioms isUnramifiedIn_of_etale_integralModel

end
end GonalityDensity

