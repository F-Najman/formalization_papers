import Theorem15

/-! # The j-invariant in Theorem 1.4 is non-CM -/

open GonalityIsogenyClass TauCeti.Isogeny WeierstrassCurve XOne37Sextic

namespace SectionFive

/-- Over any algebraic extension of `ℚ`, an elliptic curve with `j = -9317` has no
complex multiplication over its separable closure. In characteristic zero this
closure is an algebraic closure. -/
theorem nonCM_of_j_eq_neg9317 {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hj : W.j = -9317) : ¬ W.HasGeometricCM := by
  classical
  let F := SeparableClosure K
  let : IsScalarTower ℚ K F := IsScalarTower.rat
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.trans ℚ K F
  let R := rationalCurve1225b2.map (algebraMap ℚ F)
  let V := W.map (algebraMap K F)
  have hR : ¬ R.HasGeometricCM :=
    not_hasGeometricCM_map_of_isAlgebraic rationalCurve1225b2_nonCM
  have hRV : R.j = V.j := by
    change (rationalCurve1225b2.map (algebraMap ℚ F)).j = (W.map (algebraMap K F)).j
    rw [map_j, map_j, rationalCurve1225b2_j, hj]
    simp only [map_neg, map_ofNat]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq R V hRV
  let e := variableChangeIsogeny C hC
  intro hW
  obtain ⟨f, hf⟩ := WeierstrassCurve.hasGeometricCM_iff.mp hW
  have hV : V.HasGeometricCM := WeierstrassCurve.hasGeometricCM_of_notMem_range_intCast hf
  exact hR ((hasGeometricCM_iff_of_isogeny e).mpr hV)

#print axioms nonCM_of_j_eq_neg9317

end SectionFive
