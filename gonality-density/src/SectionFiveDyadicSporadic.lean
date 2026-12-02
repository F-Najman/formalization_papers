import SectionFiveDyadicTower
import SectionFiveLiftComparison
import SectionFiveGenericDegree

/-! # Theorem 1.4 for every dyadic lift of a level-37 point -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open RationalYOneCompactification SporadicIsogenyDescent GonalityIsogenyClass
open SectionFiveForgetfulOpen SporadicLifts

namespace SectionFive
noncomputable section

private theorem level37_ge_four : 4 ≤ 37 := by decide
abbrev curve37 := curve 37 level37_ge_four

/-- The forgetful morphism has constant fibre rank, including at the cusps. -/
theorem dyadicForget_rank (n : ℕ) (y : curve37) :
    (dyadicForget n).finrank y = 3 * 4^n := by
  classical
  let := rationalOpenIntegral 37 level37_ge_four
  let := rationalOpenIntegral (level n) (four_le_level n)
  apply SectionFiveGenericDegree.finrank_eq_of_geometricFiberCard
    (inclusion (level n) (four_le_level n)) (inclusion 37 level37_ge_four) (dyadicForget n)
    (forgetful 37 (2^(n+1)) level37_ge_four (by positivity)) (inclusion_forgetLevel _ _)
  intro K _ _ _ a
  exact GonalitySectionFive.natCard_rationalForgetfulDyadicFiber n a

theorem dyadicForget_degree (n : ℕ) :
    Module.finrank (dyadicForget n).functionFieldMap.hom.fieldRange (dyadicCurve n).functionField =
    3 * 4^n := by
  rw [← (dyadicForget n).finrank_eq_finrank_fieldRange_functionFieldMap (genericPoint curve37)]
  exact dyadicForget_rank n _

/-- Every lift of a degree-six point has degree at most 18·4ⁿ. -/
theorem dyadic_lift_degree (n : ℕ) (y : dyadicCurve n)
    (h : (curve37 ↘ Spec (.of ℚ)).residueDegree (dyadicForget n y) = 6) :
    (dyadicCurve n ↘ Spec (.of ℚ)).residueDegree y ≤ 18*4^n := by
  have H := lift_degree_le (curve37 ↘ Spec (.of ℚ)) (dyadicForget n) y
  rw [dyadicForget_degree, h, show dyadicForget n ≫ (curve37 ↘ Spec (.of ℚ)) =
    (dyadicCurve n ↘ Spec (.of ℚ)) from forgetLevel_over _ _] at H
  nlinarith only [H]

theorem dyadic_levels_infinite : (Set.range level).Infinite := by
  apply Set.infinite_range_of_injective
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro n
  unfold level
  rw [pow_succ 2 (n+1)]
  have hp : 0 < 2^(n+1) := by positivity
  omega

/-- Theorem 1.4 on X₁(37·2^(n+1)). Every point over a degree-six closed point is sporadic. -/
theorem theorem14_dyadic (x : curve37) (hc : IsClosed ({x} : Set curve37))
    (hx : (curve37 ↘ Spec (.of ℚ)).residueDegree x = 6) (n : ℕ)
    (y : dyadicCurve n) (hy : dyadicForget n y = x) :
    IsSporadic (dyadicCurve n ↘ Spec (.of ℚ)) y := by
  subst x
  exact dyadic_lifts_sporadic_of_degree_le n (dyadicForget_degree n).le y hc hx

theorem curve37_densityBound : DensityBound (curve37 ↘ Spec (.of ℚ)) 684 96 := by
  apply density_descends_forgetLevel level37_ge_four (by decide : 0 < 2^(0+1)) 3 684 96 (by decide)
  · exact (dyadicForget_degree 0).le.trans (by decide)
  · exact dyadic_densityBound 0

theorem curve37_sporadic (x : curve37) (hc : IsClosed ({x} : Set curve37))
    (hx : (curve37 ↘ Spec (.of ℚ)).residueDegree x ≤ 6) : IsSporadic (curve37 ↘ Spec (.of ℚ)) x :=
  isSporadic_of_densityBound _ curve37_densityBound hc (by omega)

/-- Van Hoeij's explicit sextic point on the smooth proper model. -/
abbrev sexticPoint : curve37 := inclusion 37 level37_ge_four XOne37Sextic.modularPoint

theorem sexticPoint_closed : IsClosed ({sexticPoint} : Set curve37) := by
  have := LocallyOfFiniteType.jacobsonSpace (curve37 ↘ Spec (.of ℚ))
  exact (SporadicCompactification.isClosed_singleton_openImmersion_iff _ _).mpr XOne37Sextic.modularPoint_closed

theorem sexticPoint_degree : (curve37 ↘ Spec (.of ℚ)).residueDegree sexticPoint = 6 := by
  have := rationalOpenIntegral 37 level37_ge_four
  rw [← SporadicCompactification.residueDegree_comp_openImmersion (curve37 ↘ Spec (.of ℚ))
    (inclusion 37 level37_ge_four), openToNormalizedCurve_comp]
  exact XOne37Sextic.modularPoint_residueDegree

/-- The non-CM elliptic curve in the explicit marked pair has the indicated modular j-value. -/
theorem sexticPoint_j_nonCM :
    NajmanSupersingular.YOneModel.geometricYOneJ
      (XOne37Sextic.rationalPoint ≫ CategoryTheory.Limits.prod.snd) = -9317 ∧
    ¬(XOne37Sextic.curve.baseChange SexticClosure).HasGeometricCM := by
  constructor
  · rw [XOne37Sextic.rationalPoint, CategoryTheory.Limits.prod.lift_snd]
    unfold NajmanSupersingular.YOneModel.geometricYOneJ
    change NajmanSupersingular.YOneModel.tateNormalFormJ
      ((UniversalTate.yOnePointsEquiv _ 37) ((UniversalTate.yOnePointsEquiv _ 37).symm _)) = _
    rw [Equiv.apply_symm_apply]
    exact XOne37Sextic.curve_j
  · exact sexticCurve_nonCM_of_rational_model rationalCurve1225b2_nonCM

/-- The explicit sextic point itself is sporadic. Its fibre is nonempty at every dyadic level
and consists entirely of sporadic points. -/
theorem sexticPoint_sporadic_lifts :
    IsSporadic (curve37 ↘ Spec (.of ℚ)) sexticPoint ∧ ∀ n : ℕ,
      (∃ y : dyadicCurve n, dyadicForget n y = sexticPoint) ∧
      ∀ y : dyadicCurve n, dyadicForget n y = sexticPoint →
        IsSporadic (dyadicCurve n ↘ Spec (.of ℚ)) y := by
  refine ⟨curve37_sporadic _ sexticPoint_closed sexticPoint_degree.le, fun n ↦ ⟨?_,?_⟩⟩
  · exact (surjective_of_isDominant_of_isClosed_range (dyadicForget n)
      (dyadicForget n).isClosedMap.isClosed_range).1 sexticPoint
  · exact theorem14_dyadic sexticPoint sexticPoint_closed sexticPoint_degree n

end
end SectionFive

#print axioms SectionFive.dyadicForget_degree
#print axioms SectionFive.theorem14_dyadic
#print axioms SectionFive.sexticPoint_j_nonCM
#print axioms SectionFive.curve37_densityBound
#print axioms SectionFive.sexticPoint_sporadic_lifts
