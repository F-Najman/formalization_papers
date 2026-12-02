import X1191.PrimeWideLattice

/-! Multiplicative independence of the prime-level Siegel products modulo constants. -/

open TauCeti TauCeti.RiemannSurface TauCeti.ModularForm
open Subgroup.CompactifiedQuotient UpperHalfPlane
open X1191.PrimeProduct X1191.PrimeSiegelOrders
open scoped MatrixGroups

namespace X1191.PrimeUnitIndependence
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- If a product is constant on the upper half-plane, all its exponents are zero. -/
theorem exponents_eq_zero_of_constant (hp : 5 ≤ p) (e : Idx p → ℤ) {z : ℂ}
    (h : ∀ τ : ℍ, product p e τ = z) : e = 0 := by
  let F := MeromorphicFunction (Surface p)
  have hz : z ≠ 0 := h UpperHalfPlane.I ▸ product_ne_zero hp e UpperHalfPlane.I
  let G : F := algebraMap ℂ F z
  have hG (τ : ℍ) : G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ) := by
    change (algebraMap ℂ F z) _ = _
    rw [h τ, MeromorphicFunction.coe_algebraMap]
  apply PrimeWideLattice.wideValue_kernel_eq_zero hp
  intro i
  rw [← order_wide hp e G hG i,
    cuspOrder_eq_of_order_eq (MeromorphicFunction.order_algebraMap hz), Int.cast_zero]

/-- Two product expressions differing by a constant have the same exponent vector. -/
theorem exponents_eq_of_mul_const (hp : 5 ≤ p) (e f : Idx p → ℤ) {z : ℂ}
    (h : ∀ τ : ℍ, product p e τ = z * product p f τ) : e = f := by
  apply sub_eq_zero.mp
  apply exponents_eq_zero_of_constant hp (e - f)
  intro τ
  have hprod : product p (e - f) τ = product p e τ / product p f τ := by
    unfold product
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Pi.sub_apply, zpow_sub₀]
    let a : Idx p → ℤ := fun j ↦ if j = i then 1 else 0
    have hn := product_ne_zero hp a τ
    convert hn using 1
    unfold product
    simp [a, apply_ite (fun d : ℤ ↦ siegelFunction (parameter p _) τ ^ d)]
  rw [hprod, h τ, mul_div_cancel_right₀ _ (product_ne_zero hp f τ)]


private instance : (PrimeCusps.group p).FiniteIndex := by
  unfold PrimeCusps.group X1191.CuspWidths.gammaUpperOne
  infer_instance

private instance : CompactSpace (Surface p) :=
  (PrimeCusps.group p).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open MeromorphicFunction

private theorem ratio_order (x : Surface p) (f g : MeromorphicFunction (Surface p))
    (n : ℕ) (a b : ℤ) (ha : order x f = a) (hb : order x g = b) :
    order x (f ^ n / g) = ((n : ℤ) * a - b : ℤ) := by
  rw [(order x).map_div, (order x).map_pow, ha, hb, ← WithTop.coe_nsmul, nsmul_eq_mul]
  rfl

private theorem scalar_of_orders (f : MeromorphicFunction (Surface p)) (d : ℤ)
    (hf : ∀ x, order x f = 0 ∨ order x f = d)
    (hfinite : ∃ x, f x ≠ OnePoint.infty) :
    ∃ z : ℂ, f = algebraMap ℂ (MeromorphicFunction (Surface p)) z := by
  by_cases hh : ∃ x y, f x ≠ f y
  · let φ : FiniteHolomorphicMap (Surface p) (OnePoint ℂ) :=
      .ofMDifferentiable f.mdifferentiable hh
    obtain ⟨x, hx⟩ := φ.surjective ((0 : ℂ) : OnePoint ℂ)
    obtain ⟨y, hy⟩ := φ.surjective OnePoint.infty
    have hx' : 0 < order x f := order_pos_iff.mpr hx
    have hy' : order y f < 0 := lt_of_not_ge fun h ↦ (order_nonneg_iff.mp h) hy
    rcases hf x with hz | hz
    · exact (lt_irrefl _ (hz ▸ hx')).elim
    · rcases hf y with hw | hw
      · exact (lt_irrefl _ (hw ▸ hy')).elim
      · exact (lt_asymm (hz ▸ hx') (hw ▸ hy')).elim
  · push Not at hh
    obtain ⟨x, hx⟩ := hfinite
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hx
    exact ⟨z, MeromorphicFunction.ext fun y ↦ by simpa using (hh y x).trans hz.symm⟩

/-- One positive power, depending only on the level, sends every analytic modular unit
with uniform narrow-cusp orders to an admissible Siegel product up to a scalar. -/
theorem exists_uniform_pow_eq_scalar_mul_product (hp : 5 ≤ p) :
    ∃ n : ℕ, 0 < n ∧ ∀ f : MeromorphicFunction (Surface p), f ≠ 0 →
      (∀ τ : ℍ, order (ofQuotient (Quotient.mk _ τ)) f = 0) →
      (∃ t : ℤ, ∀ P : Orbit p, P ∉ Set.range (PrimeCusps.labelled (p := p)) →
        order (ofCusp P) f = t) →
      ∃ e : Idx p → ℤ, ∃ s : ℤ, Admissible p e s ∧
        ∃ z : ℂˣ, ∃ G : MeromorphicFunction (Surface p),
          (∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ)) ∧
          f ^ n = algebraMap ℂ (MeromorphicFunction (Surface p)) (z : ℂ) * G := by
  classical
  obtain ⟨n, hn, hwide⟩ := PrimeWideLattice.exists_uniform_wideOrders hp
  refine ⟨n, hn, fun f hf hopen ⟨t, hnarrow⟩ ↦ ?_⟩
  let cusp := PrimeCusps.labelled (p := p)
  have hfin (c : Idx p) : ∃ v : ℤ, order (ofCusp (cusp c)) f = v :=
    WithTop.ne_top_iff_exists.mp ((order (ofCusp (cusp c))).ne_top_iff.mpr hf) |>.imp
      (fun _ h ↦ h.symm)
  choose v hv using hfin
  obtain ⟨a, hw⟩ := hwide v
  obtain ⟨s, ha⟩ := a.property
  obtain ⟨G, hG⟩ := PrimeProduct.exists_meromorphic (by omega : p ≠ 2) a.val s ha
  have hg0 (τ : ℍ) : order (ofQuotient (Quotient.mk _ τ)) G = 0 := by
    rw [order_eq_zero_iff, hG τ]
    exact ⟨fun h ↦ product_ne_zero hp a.val τ (OnePoint.coe_injective h),
      OnePoint.coe_ne_infty _⟩
  have hgne : G ≠ 0 := by
    intro h
    have hh := hG UpperHalfPlane.I
    rw [h, MeromorphicFunction.coe_zero] at hh
    exact product_ne_zero hp a.val _ (OnePoint.coe_injective hh.symm)
  have hgwide (i : Idx p) :
      order (ofCusp (cusp i)) G = ((n : ℤ) * v i : ℤ) := by
    obtain ⟨m, hm⟩ := (WithTop.ne_top_iff_exists.mp
      ((order (ofCusp (cusp i))).ne_top_iff.mpr hgne)).imp (fun _ h ↦ h.symm)
    have h := order_wide hp a.val G hG i
    change (cuspOrder G (cusp i) : ℝ) = _ at h
    rw [cuspOrder_eq_of_order_eq hm, ← PrimeWideLattice.cast_wideOrders hp, hw] at h
    have he : m = (n : ℤ) * v i := by
      change (m : ℝ) = (((n : ℤ) * v i : ℤ) : ℝ) at h
      exact_mod_cast h
    rw [hm, he]
  have hord : ∀ x, order x (f ^ n / G) = 0 ∨
      order x (f ^ n / G) = ((n : ℤ) * t - s : ℤ) := by
    intro x
    cases x with
    | ofQuotient q =>
      induction q using Quotient.inductionOn with | _ τ =>
        exact Or.inl (by simpa using ratio_order _ f G n 0 0 (hopen _) (hg0 _))
    | ofCusp P =>
      by_cases hP : P ∈ Set.range (PrimeCusps.labelled (p := p))
      · obtain ⟨i, rfl⟩ := hP
        exact Or.inl (by simpa using ratio_order _ f G n _ _ (hv i) (hgwide i))
      · exact Or.inr (ratio_order _ f G n _ _ (hnarrow P hP)
          (order_narrow hp a.val s ha G hG P hP))
  have hfinite : ∃ x, (f ^ n / G) x ≠ OnePoint.infty := by
    refine ⟨ofQuotient (Quotient.mk _ UpperHalfPlane.I), order_nonneg_iff.mp ?_⟩
    rw [ratio_order _ f G n 0 0 (hopen _) (hg0 _)]
    simp
  obtain ⟨z, hz⟩ := scalar_of_orders _ _ hord hfinite
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, map_zero] at hz
    exact (div_ne_zero (pow_ne_zero n hf) hgne) hz
  exact ⟨a.val, s, ha, Units.mk0 z hz0, G, hG, (div_eq_iff hgne).mp hz⟩

#print axioms exists_uniform_pow_eq_scalar_mul_product
#print axioms exponents_eq_zero_of_constant

end
end X1191.PrimeUnitIndependence
