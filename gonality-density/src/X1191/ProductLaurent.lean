import X1191.ArithmeticDescent
import X1191.SiegelDescent
import X1191.SiegelEulerIdentity
import X1191.SiegelEulerTaylor
import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-! The intrinsic Laurent expansion of the Siegel products. -/

open TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient _root_.UpperHalfPlane
open Function.Periodic
open scoped MatrixGroups

namespace X1191.ProductLaurent
open CuspOrders SiegelOrders

noncomputable section

/-- A holomorphic function of the cusp parameter contributes its Taylor series, shifted
by the displayed integral exponent of the parameter. -/
theorem laurentQExpansion_qParam_zpow_mul {h : ℝ} (hh : 0 < h) (m : ℤ)
    {t : ℂ → ℂ} (ht : AnalyticAt ℂ t 0) :
    UpperHalfPlane.laurentQExpansion h (fun τ : ℍ ↦ qParam h τ ^ m * t (qParam h τ)) =
      HahnSeries.single m 1 * (taylorSeries t 0 : LaurentSeries ℂ) := by
  let q : ℍ → ℂ := fun τ ↦ qParam h τ
  let g : ℍ → ℂ := fun τ ↦ t (qParam h τ)
  have hq := UpperHalfPlane.analyticAt_cuspFunction_qParam h
  have he := UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq hh ht.continuousAt
  have hg : AnalyticAt ℂ (cuspFunction h g) 0 := ht.congr he.symm
  have hTaylor : qExpansion h g = taylorSeries t 0 :=
    (UpperHalfPlane.qExpansion_eq_taylorSeries hg).trans (taylorSeries_congr he)
  have hqm : _root_.MeromorphicAt (cuspFunction h (q ^ m)) 0 := by
    cases m with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
        UpperHalfPlane.meromorphicAt_cuspFunction_pow hq.meromorphicAt n
    | negSucc n =>
      rw [zpow_negSucc]
      exact UpperHalfPlane.meromorphicAt_cuspFunction_inv
        (UpperHalfPlane.meromorphicAt_cuspFunction_pow hq.meromorphicAt (n + 1))
  change UpperHalfPlane.laurentQExpansion h (q ^ m * g) = _
  rw [UpperHalfPlane.laurentQExpansion_mul hqm hg.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_zpow hq.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hq,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hg,
    UpperHalfPlane.qExpansion_qParam hh, HahnSeries.ofPowerSeries_X, ← RatFunc.single_zpow,
    hTaylor]

/-- The width-191 expansion before replacing the Taylor series by the formal Euler product. -/
theorem expansion_taylor (e : CuspOrders.Vector) (s : ℤ) (ha : Admissible e s) :
    laurentQExpansion (cuspDatumInftyGamma 191)
      (ArithmeticDescent.upperLevelMap (meromorphicProduct e s ha)) =
      HahnSeries.single (orderAt e 0) 1 *
        (taylorSeries (SiegelEulerTaylor.reduced (e ∘ SiegelEulerIdentity.labelEquiv.symm)) 0 :
          LaurentSeries ℂ) := by
  rw [laurentQExpansion_cuspDatumInftyGamma]
  have hfun : (fun τ : ℍ ↦
        (ArithmeticDescent.upperLevelMap (meromorphicProduct e s ha)).finitePart
          (ofQuotient (Quotient.mk _ τ))) =
      fun τ : ℍ ↦ qParam 191 τ ^ orderAt e 0 *
        SiegelEulerTaylor.reduced (e ∘ SiegelEulerIdentity.labelEquiv.symm) (qParam 191 τ) := by
    funext τ
    simp only [ArithmeticDescent.upperLevelMap, Subgroup.finitePart_compactifiedQuotientComap,
      Function.comp_apply, Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk]
    exact (MeromorphicFunction.finitePart_of_eq_coe (meromorphicProduct_apply e s ha τ)).trans
      (SiegelEulerIdentity.product_eq e s ha τ)
  rw [hfun]
  exact laurentQExpansion_qParam_zpow_mul (by norm_num) _ (SiegelEulerTaylor.analyticAt_reduced _)

/-- The lowest exponent is the cusp order, and its coefficient is one. -/
theorem order_leadingCoeff (e : CuspOrders.Vector) (s : ℤ) (ha : Admissible e s) :
    let L := laurentQExpansion (cuspDatumInftyGamma 191)
      (ArithmeticDescent.upperLevelMap (meromorphicProduct e s ha))
    L.order = orderAt e 0 ∧ L.leadingCoeff = 1 := by
  simp only [expansion_taylor]
  let m := orderAt e 0
  let t := SiegelEulerTaylor.reduced (e ∘ SiegelEulerIdentity.labelEquiv.symm)
  let L : LaurentSeries ℂ := HahnSeries.single m 1 * (taylorSeries t 0 : LaurentSeries ℂ)
  change L.order = m ∧ L.leadingCoeff = 1
  have hm : L.coeff m = 1 := by
    change (HahnSeries.single m 1 * (taylorSeries t 0 : LaurentSeries ℂ)).coeff m = 1
    rw [HahnSeries.coeff_single_mul, one_mul, sub_self, PowerSeries.coeff_coe]
    simp only [lt_self_iff_false, ite_false, Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries, t,
      SiegelEulerTaylor.reduced_zero]
  have hne : L.coeff m ≠ 0 := by rw [hm]; exact one_ne_zero
  have ho : L.order = m := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hne)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hne)).mpr fun j hj ↦ by
      change (HahnSeries.single m 1 * (taylorSeries t 0 : LaurentSeries ℂ)).coeff j = 0
      rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
        ite_eq_left (sub_neg.mpr hj)])
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hm]⟩

/-- The Laurent expansion is the normalized integral formal Euler product shifted by the
cusp order. -/
theorem expansion (e : CuspOrders.Vector) (s : ℤ) (ha : Admissible e s) :
    laurentQExpansion (cuspDatumInftyGamma 191)
      (ArithmeticDescent.upperLevelMap (meromorphicProduct e s ha)) =
      HahnSeries.single (orderAt e 0) 1 *
        ((PowerSeries.map (Int.castRingHom ℂ)
          (StrengIntegrality.reducedProduct (e ∘ SiegelEulerIdentity.labelEquiv.symm))) :
          LaurentSeries ℂ) := by
  rw [expansion_taylor, SiegelEulerTaylor.taylorSeries_reduced]

#print axioms expansion

end
end X1191.ProductLaurent
