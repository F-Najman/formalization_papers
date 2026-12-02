import Theorem12SquareAnalytic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-! # The square-level analytic cover of an arbitrary congruence quotient -/

open TauCeti TauCeti.RiemannSurface CongruenceSubgroup
open scoped MatrixGroups Manifold
namespace Theorem12
noncomputable section

abbrev analyticCurve (Γ : Subgroup SL(2,ℤ)) := (Γ.map sl2zToPSL2R).CompactifiedQuotient

variable {M : ℕ} [NeZero M] {Γ : Subgroup SL(2,ℤ)}

private instance principalCompact : CompactSpace (analyticCurve (Gamma M)) :=
  (Subgroup.isCofinite_map_sl2zToPSL2R (Gamma M)).compactSpace_compactifiedQuotient
private instance oneCompact : CompactSpace (analyticCurve (Gamma1 (M^2))) :=
  (Subgroup.isCofinite_map_sl2zToPSL2R (Gamma1 (M^2))).compactSpace_compactifiedQuotient

private theorem relFinite : ((Gamma M).map sl2zToPSL2R).IsFiniteRelIndex (Γ.map sl2zToPSL2R) :=
  Subgroup.isFiniteRelIndex_of_le_right _ Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R

/-- The holomorphic map of compact curves induced by the square-level isogeny and the
principal-to-congruence quotient. -/
def squareCongruenceCover (hM : 3 ≤ M) (hΓ : Gamma M ≤ Γ) :
    FiniteHolomorphicMap (analyticCurve (Gamma1 (M^2))) (analyticCurve Γ) :=
  let _ := relFinite (M := M) (Γ := Γ)
  (Fuchsian.compactifiedQuotientFiniteHolomorphicMap (Subgroup.map_mono hΓ)).comp
    (squareAnalyticCover M hM)

theorem degree_squareCongruenceCover (hM : 4 ≤ M) (hΓ : Gamma M ≤ Γ) :
    degree (squareCongruenceCover (by omega : 3 ≤ M) hΓ) * modularIndex Γ =
      modularIndex (Gamma1 (M^2)) := by
  let _ := relFinite (M := M) (Γ := Γ)
  have he := Subgroup.relIndex_mul_relIndex ((Gamma M).map sl2zToPSL2R) (Γ.map sl2zToPSL2R)
    psl2zToPSL2R.range (Subgroup.map_mono hΓ) Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [Subgroup.relIndex_map_sl2zToPSL2R,Subgroup.relIndex_map_sl2zToPSL2R] at he
  rw [squareCongruenceCover, degree_comp, degree_squareAnalyticCover,
    Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap, Subgroup.degree_compactifiedQuotientMap,
    squareLevel_index M hM, modularIndex_eq_withCenter, modularIndex_eq_withCenter]
  change _ * M * _ = M * _
  rw [mul_comm _ M, mul_assoc, ← he]
  rfl

open TheoremTwelve GonalitySpecialization

/-- A degree comparison just on Γ₁(M²) suffices for the bound on every holomorphic
pencil on a congruence quotient of level M. -/
theorem analytic_pencil_bound_of_gammaOne_comparison (hM : 4 ≤ M) (hΓ : Gamma M ≤ Γ)
    (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ M)
    (compare : letI := gammaOneComplex_geometricallyIntegral (M^2) (by nlinarith)
      ∀ f : FiniteHolomorphicMap (analyticCurve (Gamma1 (M^2))) (OnePoint ℂ),
        fieldMorphismGonality (gammaOneComplexStructure (M^2)) ≤ degree f)
    (f : FiniteHolomorphicMap (analyticCurve Γ) (OnePoint ℂ)) :
    ((p:ℚ)-1)/(12*((p:ℚ)^2+1)) * modularIndex Γ ≤ (degree f : ℚ) := by
  let : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  let : CompactSpace (analyticCurve Γ) :=
    (Subgroup.isCofinite_map_sl2zToPSL2R Γ).compactSpace_compactifiedQuotient
  let q := squareCongruenceCover (by omega : 3 ≤ M) hΓ
  have hd : degree q * modularIndex Γ = modularIndex (Gamma1 (M^2)) :=
    degree_squareCongruenceCover hM hΓ
  have hpos : (0 : ℚ) < degree q := by
    have H := modularIndex_pos (Γ := Gamma1 (M^2)) (M := M^2) (Gamma_le_Gamma1 (M^2))
    have : 0 < degree q * modularIndex Γ := hd.symm ▸ H
    exact_mod_cast (Nat.pos_of_mul_pos_right this)
  have h := gammaOne_complex_projectiveIndex_bound (M^2) p (by nlinarith)
    (fun h ↦ hp ((Fact.out : p.Prime).dvd_of_dvd_pow h))
  have h' := compare (f.comp q)
  rw [degree_comp] at h'
  rw [← hd, Nat.cast_mul] at h
  apply (le_of_mul_le_mul_right _ hpos)
  calc
    _ = ((p:ℚ)-1)/(12*((p:ℚ)^2+1)) * ((degree q:ℚ) * modularIndex Γ) := by ring
    _ ≤ _ := h
    _ ≤ _ := by exact_mod_cast h'

#print axioms degree_squareCongruenceCover
#print axioms analytic_pencil_bound_of_gammaOne_comparison
end
end Theorem12
