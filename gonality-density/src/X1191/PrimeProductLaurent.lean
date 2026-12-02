import X1191.ProductLaurent
import X1191.PrimeEulerIdentity

/-! The intrinsic Laurent expansion of a prime-level Siegel product at the width-p cusp. -/
open TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient _root_.UpperHalfPlane
open Function.Periodic CongruenceSubgroup
open scoped MatrixGroups

namespace X1191.PrimeProductLaurent
open PrimeProduct PrimeSiegelOrders PrimeEulerIdentity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem principal_le_upper (p : ℕ) : Gamma p ≤ PrimeCusps.group p := by
  intro g hg
  obtain ⟨ha,hc,hb,hd⟩ := Gamma_mem.mp hg
  exact (CuspWidths.mem_gammaUpperOne _ _).mpr ⟨ha,hd,hc⟩

abbrev upperLevelMap (p : ℕ) [NeZero p] := Subgroup.compactifiedQuotientComap
  (Subgroup.map_mono (principal_le_upper p) :
    (Gamma p).map sl2zToPSL2R ≤ (PrimeCusps.group p).map sl2zToPSL2R)

/-- The width-p expansion before replacing the Taylor series by the formal Euler product. -/
theorem expansion_taylor (hp : 5 ≤ p) (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s)
    (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ)) :
    laurentQExpansion (cuspDatumInftyGamma p)
      (upperLevelMap p G) =
      HahnSeries.single (cuspExponent G) 1 *
        (taylorSeries (PrimeEulerTaylor.reduced ((p-1)/2) e) 0 :
          LaurentSeries ℂ) := by
  rw [laurentQExpansion_cuspDatumInftyGamma]
  have hfun : (fun τ : ℍ ↦
        (upperLevelMap p G).finitePart
          (ofQuotient (Quotient.mk _ τ))) =
      fun τ : ℍ ↦ qParam p τ ^ cuspExponent G *
        PrimeEulerTaylor.reduced ((p-1)/2) e (qParam p τ) := by
    funext τ
    simp only [upperLevelMap, Subgroup.finitePart_compactifiedQuotientComap,
      Function.comp_apply, Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk]
    exact (MeromorphicFunction.finitePart_of_eq_coe (hG τ)).trans
      (PrimeEulerIdentity.product_eq hp e s ha G hG τ)
  rw [hfun]
  exact ProductLaurent.laurentQExpansion_qParam_zpow_mul (by positivity) _ (PrimeEulerTaylor.analyticAt_reduced _ _)

/-- The lowest exponent is the cusp order, and its coefficient is one. -/
theorem order_leadingCoeff (hp : 5 ≤ p) (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s)
    (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ)) :
    let L := laurentQExpansion (cuspDatumInftyGamma p)
      (upperLevelMap p G)
    L.order = cuspExponent G ∧ L.leadingCoeff = 1 := by
  simp only [expansion_taylor hp e s ha G hG]
  let m := cuspExponent G
  let t := PrimeEulerTaylor.reduced ((p-1)/2) e
  let L : LaurentSeries ℂ := HahnSeries.single m 1 * (taylorSeries t 0 : LaurentSeries ℂ)
  change L.order = m ∧ L.leadingCoeff = 1
  have hm : L.coeff m = 1 := by
    change (HahnSeries.single m 1 * (taylorSeries t 0 : LaurentSeries ℂ)).coeff m = 1
    rw [HahnSeries.coeff_single_mul, one_mul, sub_self, PowerSeries.coeff_coe]
    simp only [lt_self_iff_false, ite_false, Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries, t,
      PrimeEulerTaylor.reduced_zero]
  have hne : L.coeff m ≠ 0 := by rw [hm]; exact one_ne_zero
  have ho : L.order = m := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hne)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hne)).mpr fun j hj ↦ by
      change (HahnSeries.single m 1 * (taylorSeries t 0 : LaurentSeries ℂ)).coeff j = 0
      rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
        ite_eq_left (sub_neg.mpr hj)])
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hm]⟩

/-- The Laurent expansion is the normalized integral formal Euler product shifted by the
cusp order. -/
theorem expansion (hp : 5 ≤ p) (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s)
    (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ)) :
    laurentQExpansion (cuspDatumInftyGamma p)
      (upperLevelMap p G) =
      HahnSeries.single (cuspExponent G) 1 *
        ((PowerSeries.map (Int.castRingHom ℂ)
          (PrimeEulerProducts.reducedProduct ((p-1)/2) e)) :
          LaurentSeries ℂ) := by
  rw [expansion_taylor hp e s ha G hG, PrimeEulerTaylor.taylorSeries_reduced]

/-- The Fourier coefficients of every admissible product are rational. -/
theorem rational_coefficients (hp : 5 ≤ p) (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s)
    (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ)) :
    upperLevelMap p G ∈ coeffSubfield (cuspDatumInftyGamma p) ⊥ := by
  apply (mem_coeffSubfield (cuspDatumInftyGamma p)).mpr
  intro j
  rw [expansion hp e s ha G hG, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs
  · exact (⊥ : Subfield ℂ).zero_mem
  · rw [PowerSeries.coeff_map]
    exact (⊥ : Subfield ℂ).intCast_mem _

#print axioms expansion

end
end X1191.PrimeProductLaurent
