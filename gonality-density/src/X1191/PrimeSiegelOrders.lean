import X1191.PrimeProduct
import X1191.IntrinsicCuspOrders
import X1191.PrimeCusps

/-! The Bernoulli cusp orders of Siegel products at prime level. -/

open Matrix Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup MulAction Subgroup
  OnePoint TauCeti TauCeti.ModularForm Complex Filter
open _root_.UpperHalfPlane Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped MatrixGroups Manifold Topology Real

namespace X1191.PrimeSiegelOrders
open PrimeProduct CuspWidths
open SiegelOrders (qLog)
noncomputable section

variable {p : ℕ}

private theorem log_order (r : Fin 2 → ℝ) (hr : ∀ m : Fin 2 → ℤ, r ≠ fun i ↦ (m i : ℝ)) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖siegelFunction r τ‖ / qLog τ) atImInfty
      (𝓝 (bernoulliFun 2 (Int.fract (r 0)) / 2)) := by
  let r' : Fin 2 → ℝ := ![Int.fract (r 0), r 1]
  let m : Fin 2 → ℤ := ![⌊r 0⌋, 0]
  have he : r = r' + fun i ↦ (m i : ℝ) := by
    ext i; fin_cases i <;> simp [r',m,Int.fract_add_floor]
  have h' : ∀ z : Fin 2 → ℤ, r' ≠ fun i ↦ (z i : ℝ) := by
    intro z hz
    apply hr (z+m)
    rw [he,hz]
    ext i
    simp
  have h := tendsto_log_norm_siegelFunction_div_log_norm_q
    (r := r') (Int.fract_nonneg _) (Int.fract_lt_one _) h'
  exact h.congr fun τ ↦ by
    change Real.log ‖siegelFunction r' τ‖ / qLog τ = Real.log ‖siegelFunction r τ‖ / qLog τ
    conv_rhs => rw [he, siegelFunction_add_intCast r' m τ.im_pos]
    simp [Complex.norm_exp]

private def row (k : Idx p) (σ : SL(2,ℤ)) :=
  parameter p k ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)

private theorem row_apply (k : Idx p) (σ : SL(2,ℤ)) (j : Fin 2) :
    row k σ j = ((k.val + 1 : ℕ) : ℝ) * σ 0 j / p := by
  simp [row, parameter, vecMul, dotProduct, Fin.sum_univ_two, mul_div_right_comm]

private theorem label_bounds {p : ℕ} (hp : 5 ≤ p) (k : Idx p) :
    0 < k.val + 1 ∧ k.val + 1 < p := by
  have := k.isLt
  omega

private theorem row_nonintegral (hp : 5 ≤ p) (k : Idx p) (σ : SL(2,ℤ)) :
    ∀ m : Fin 2 → ℤ, row k σ ≠ fun i ↦ (m i : ℝ) := by
  intro m hm
  have hmul (j : Fin 2) : ((k.val + 1 : ℕ) : ℤ) * σ 0 j = (p : ℤ) * m j := by
    have he := congrFun hm j
    rw [row_apply] at he
    exact_mod_cast (show ((k.val + 1 : ℕ) : ℝ) * σ 0 j = (p : ℝ) * (m j : ℝ) by
      exact (div_eq_iff (by positivity : (p : ℝ) ≠ 0)).mp he |>.trans (mul_comm _ _))
  have hdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by simpa only [det_fin_two] using σ.det_coe
  have hd : (p : ℤ) ∣ ((k.val + 1 : ℕ) : ℤ) := by
    refine ⟨m 0 * σ 1 1 - m 1 * σ 1 0, ?_⟩
    linear_combination (σ 1 1) * hmul 0 - (σ 1 0) * hmul 1 - ((k.val + 1 : ℕ) : ℤ) * hdet
  have hkp := (label_bounds hp k).2
  have hk0 : (0 : ℤ) < (k.val + 1 : ℕ) := by positivity
  have hkp' : ((k.val + 1 : ℕ) : ℤ) < p := by exact_mod_cast hkp
  obtain ⟨m, hm⟩ := hd
  have hp0 : (0 : ℤ) < p := by positivity
  have hm0 : 0 < m := pos_of_mul_pos_right (hm ▸ hk0) hp0.le
  have hpm : (p : ℤ) ≤ (p : ℤ) * m := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) hp0.le
  omega

/-- A product of the Siegel generators has no zero or pole in the upper half-plane. -/
theorem product_ne_zero (hp : 5 ≤ p) (e : Idx p → ℤ) (τ : ℍ) : product p e τ ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  apply zpow_ne_zero
  apply siegelFunction_ne_zero _ τ.im_pos
  simpa [row] using row_nonintegral hp k (1 : SL(2,ℤ))

/-- Logarithmic order in q at σ∞, for every integral exponent vector. -/
theorem product_log_order (hp : 5 ≤ p) (e : Idx p → ℤ) (σ : SL(2,ℤ)) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖product p e (σ • τ)‖ / qLog τ) atImInfty
      (𝓝 (∑ k, (e k : ℝ) * (bernoulliFun 2
        (Int.fract (((k.val + 1 : ℕ) : ℝ) * σ 0 0 / p)) / 2))) := by
  have hl (k : Idx p) := (log_order (row k σ) (row_nonintegral hp k σ)).const_mul (e k : ℝ)
  simp_rw [row_apply] at hl
  apply (tendsto_finsetSum Finset.univ fun k _ ↦ hl k).congr
  intro τ
  change (∑ k, (e k : ℝ) * (Real.log ‖siegelFunction (row k σ) τ‖ / qLog τ)) = _
  have hnorm (k : Idx p) : ‖siegelFunction (parameter p k) ↑(σ • τ)‖ = ‖siegelFunction (row k σ) τ‖ := by
    rw [siegelFunction_smul_eq_etaMultiplier_sq_mul, norm_mul, norm_pow, norm_etaMultiplier]
    simp [row]
  unfold product
  rw [norm_prod]
  simp_rw [norm_zpow, hnorm]
  rw [Real.log_prod (fun k _ ↦ zpow_ne_zero _ (norm_ne_zero_iff.mpr
    (siegelFunction_ne_zero (row_nonintegral hp k σ) τ.im_pos))), Finset.sum_div]
  simp only [Real.log_zpow, mul_div_assoc]


abbrev effectiveGroup (p : ℕ) := (PrimeCusps.group p).map sl2zToPSL2R

abbrev Surface (p : ℕ) := (effectiveGroup p).CompactifiedQuotient

variable [Fact p.Prime]

private instance : (PrimeCusps.group p).FiniteIndex := by
  unfold PrimeCusps.group gammaUpperOne
  infer_instance

def width (p : ℕ) (γ : SL(2, ℤ)) : ℕ := if (γ 0 0 : ZMod p) = 0 then 1 else p

private theorem period_iff (γ : SL(2,ℤ)) (m : ℤ) :
    γ * ModularGroup.T ^ m * γ⁻¹ ∈ (PrimeCusps.group p) ↔ (width p γ : ℤ) ∣ m := by
  rw [conjugate_translation_mem p]
  by_cases hz : (γ 0 0 : ZMod p) = 0 <;>
    simp [width, hz, ZMod.intCast_zmod_eq_zero_iff_dvd]

private def gen (p : ℕ) (γ : SL(2,ℤ)) := γ * ModularGroup.T ^ (width p γ : ℤ) * γ⁻¹

private theorem gen_mem (γ : SL(2,ℤ)) : gen p γ ∈ (PrimeCusps.group p) :=
  (period_iff γ _).mpr dvd_rfl

omit [Fact p.Prime] in
private theorem image_gen (γ : SL(2,ℤ)) : sl2zToPSL2R (gen p γ) =
    sl2zToPSL2R γ * upperRightHom (width p γ : ℝ) * (sl2zToPSL2R γ)⁻¹ := by
  rw [gen, map_mul, map_mul, map_inv, UpperHalfPlane.sl2zToPSL2R_T_zpow, Int.cast_natCast]

private theorem stabilizer_pow (hp : 5 ≤ p) {γ a : SL(2,ℤ)} (ha : a ∈ (PrimeCusps.group p))
    (hc : (γ⁻¹ * a * γ) 1 0 = 0) :
    ∃ k : ℤ, sl2zToPSL2R a = sl2zToPSL2R ((gen p γ) ^ k) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, γ⁻¹ * a * γ = ModularGroup.T ^ m ∨
      γ⁻¹ * a * γ = -ModularGroup.T ^ m := by
    rcases ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h
    exacts [⟨_, .inl h⟩, ⟨_, .inr h⟩]
  have ha' : a = γ * (γ⁻¹ * a * γ) * γ⁻¹ := by group
  replace hm : a = γ * ModularGroup.T ^ m * γ⁻¹ ∨ a = -(γ * ModularGroup.T ^ m * γ⁻¹) := by
    rcases hm with h | h <;> rw [h] at ha'
    · exact .inl ha'
    · exact .inr (by simpa only [mul_neg, neg_mul] using ha')
  rcases hm with rfl | rfl
  · obtain ⟨k, rfl⟩ := (period_iff γ m).mp ha
    exact ⟨k, by rw [gen, conj_zpow, ← _root_.zpow_mul]⟩
  · exact False.elim (neg_translation_not_mem hp γ m ha)

/-- A normalized cusp datum whose real width is the signed integral translation width. -/
def datum (hp : 5 ≤ p) (γ : SL(2, ℤ)) : (effectiveGroup p).CuspDatum where
  cusp := sl2zToPSL2R γ • ∞
  scaling := (sl2zToPSL2R γ)⁻¹
  generator := ⟨sl2zToPSL2R (gen p γ), Subgroup.mem_map_of_mem _ (gen_mem γ)⟩
  width := width p γ
  width_pos := by
    unfold width
    split
    · norm_num
    · exact_mod_cast (show 0 < p by omega)
  zpowers_generator := by
    refine le_antisymm ?_ ?_
    · rw [zpowers_le, mem_stabilizer_iff, Subgroup.smul_def, Subgroup.coe_mk,
        image_gen, mul_smul, mul_smul, inv_smul_smul, upperRightHom_smul_infty]
    · rintro ⟨_, a, ha, rfl⟩ hg
      have hc : (γ⁻¹ * a * γ) 1 0 = 0 := by
        rw [← sl2zToPSL2R_smul_infty_eq_infty_iff, map_mul, map_mul, map_inv, mul_smul,
          mul_smul, inv_smul_eq_iff]
        exact mem_stabilizer_iff.mp hg
      obtain ⟨k, hk⟩ := stabilizer_pow hp ha hc
      exact mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp [hk])⟩
  scaling_mul_generator_mul_inv := by
    rw [Subgroup.coe_mk, image_gen, inv_inv]
    simp [mul_assoc]

theorem datum_orbit (hp : 5 ≤ p) (γ : SL(2,ℤ)) : (datum hp γ).cuspOrbit = (PrimeCusps.group p).cuspOrbitOfSL2Z γ :=
  Subtype.ext (by rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val]; rfl)

open TauCeti.Subgroup.CuspDatum

/-- The valuation at a cusp is the Bernoulli sum, scaled by the cusp width. -/
theorem order_at_cusp (hp : 5 ≤ p) (e : Idx p → ℤ) (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ))
    (γ : SL(2,ℤ)) :
    ∃ n : ℤ, MeromorphicFunction.order (ofCusp ((PrimeCusps.group p).cuspOrbitOfSL2Z γ)) G = n ∧
      (n : ℝ) = (width p γ : ℝ) * ∑ k, (e k : ℝ) * (bernoulliFun 2
        (Int.fract (((k.val + 1 : ℕ) : ℝ) * γ 0 0 / p)) / 2) := by
  let D := datum hp γ
  let f := cuspExtension D (product p e)
  have hev (z : ℍ) : G.finitePart (ofQuotient (Quotient.mk _ z)) = product p e z :=
    MeromorphicFunction.finitePart_of_eq_coe (hG z)
  have hne : G ≠ 0 := by
    intro hz
    have h := hev UpperHalfPlane.I
    rw [hz, MeromorphicFunction.finitePart_zero, Pi.zero_apply] at h
    exact product_ne_zero hp e UpperHalfPlane.I h.symm
  have hh : _root_.MeromorphicAt f 0 :=
    (meromorphicAt_ofCusp_iff D hev).mp (G.meromorphicAt_finitePart _)
  have hc : MeromorphicFunction.order (ofCusp D.cuspOrbit) G = _root_.meromorphicOrderAt f 0 :=
    (MeromorphicFunction.order_apply _ _).trans (meromorphicOrderAt_ofCusp D hev)
  have hfin : _root_.meromorphicOrderAt f 0 ≠ ⊤ := hc ▸
    (MeromorphicFunction.order _).ne_top_iff.mpr hne
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  refine ⟨n, ?_, ?_⟩
  · rw [← datum_orbit hp γ]
    exact hc.trans hn.symm
  have hinv (g : stabilizer (effectiveGroup p) D.cusp) (z : ℍ) :
      product p e (g • z) = product p e z := by
    rw [← hev, ← hev]
    exact congrArg (fun q ↦ G.finitePart (ofQuotient q)) (Quotient.sound ⟨g.val, rfl⟩)
  have hchart (τ : ℍ) :
      f (Function.Periodic.qParam (width p γ : ℝ) τ) = product p e (γ • τ) := by
    have he := cuspExtension_coordinate D (product p e) hinv ((sl2zToPSL2R γ) • τ)
    rw [coordinate_apply] at he
    change f (Function.Periodic.qParam (width p γ : ℝ)
      (((sl2zToPSL2R γ)⁻¹ • (sl2zToPSL2R γ • τ) : ℍ) : ℂ)) = _ at he
    rw [inv_smul_smul] at he
    exact he.trans (congrArg (product p e) (_root_.UpperHalfPlane.sl2zToPSL2R_smul γ τ))
  have hw : 0 < (width p γ : ℝ) := D.width_pos
  have he (z : ℍ) : Real.log ‖Function.Periodic.qParam (width p γ : ℝ) z‖ =
      qLog z / width p γ := by
    simp [Function.Periodic.norm_qParam, qLog, Complex.norm_exp, Complex.mul_re, neg_mul]
  have hlim := (IntrinsicCuspOrders.tendsto_log_norm_of_order hh hn.symm).comp
    (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty hw)
  have hlim' : Tendsto (fun τ : ℍ ↦ Real.log ‖product p e (γ • τ)‖ / (qLog τ / width p γ))
      atImInfty (𝓝 (n : ℝ)) :=
    hlim.congr fun τ ↦ by
      change Real.log ‖f (Function.Periodic.qParam (width p γ : ℝ) τ)‖ /
        Real.log ‖Function.Periodic.qParam (width p γ : ℝ) τ‖ = _
      rw [hchart, he]
  apply tendsto_nhds_unique hlim'
  exact ((product_log_order hp e γ).const_mul (width p γ : ℝ)).congr fun τ ↦ by
    dsimp
    rw [div_div_eq_mul_div]
    ring

abbrev Orbit (p : ℕ) := (effectiveGroup p).CuspOrbit

/-- The integer order of a nonzero meromorphic function at a cusp. -/
def cuspOrder (G : MeromorphicFunction (Surface p)) (P : Orbit p) : ℤ :=
  (MeromorphicFunction.order (ofCusp P) G).untop₀

omit [Fact p.Prime] in
theorem cuspOrder_eq_of_order_eq {G : MeromorphicFunction (Surface p)} {P : Orbit p} {n : ℤ}
    (h : MeromorphicFunction.order (ofCusp P) G = n) : cuspOrder G P = n := by
  simp [cuspOrder, h]

/-- The second Bernoulli polynomial of the fractional part is even. -/
theorem bernoulli_fract_neg (x : ℝ) :
    bernoulliFun 2 (Int.fract (-x)) = bernoulliFun 2 (Int.fract x) := by
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h, bernoulliFun_two, bernoulliFun_two]
    ring

omit [Fact p.Prime] in
/-- The Bernoulli value is unchanged by replacing a cusp numerator by a congruent one. -/
theorem bernoulli_congr (hp : 0 < p) (k : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD p]) :
    bernoulliFun 2 (Int.fract ((k : ℝ) * a / p)) =
      bernoulliFun 2 (Int.fract ((k : ℝ) * b / p)) := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hab
  have hmr : (b : ℝ) - a = (p : ℝ) * m := by exact_mod_cast hm
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hh : (k : ℝ) * b / p = (k : ℝ) * a / p + (↑((k : ℤ)*m) : ℝ) := by
    push_cast
    field_simp [hp0]
    linear_combination (k : ℝ) * hmr
  rw [hh, Int.fract_add_intCast]

/-- The Bernoulli sum at the labelled wide cusp `i` in the paper's width convention. -/
def wideValue (p : ℕ) (e : Idx p → ℤ) (i : Idx p) : ℝ :=
  (p : ℝ) * ∑ k, (e k : ℝ) * (bernoulliFun 2
    (Int.fract (((k.val + 1 : ℕ) : ℝ) * (i.val + 1 : ℕ) / p)) / 2)

/-- The order at each labelled wide cusp is its width-`p` Bernoulli sum. -/
theorem order_wide (hp : 5 ≤ p) (e : Idx p → ℤ) (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ))
    (i : Idx p) :
    (cuspOrder G (PrimeCusps.labelled (p := p) i) : ℝ) = wideValue p e i := by
  obtain ⟨γ, hγ⟩ := (PrimeCusps.group p).cuspOrbitOfSL2Z_surjective
    (PrimeCusps.labelled (p := p) i)
  obtain ⟨n, hn, hnr⟩ := order_at_cusp hp e G hG γ
  have hwidth : width p γ = p := by
    apply ite_eq_right
    exact (PrimeCusps.orbit_mem_range_labelled_iff (by omega : p ≠ 2) γ).mp ⟨i, hγ.symm⟩
  rw [← hγ, cuspOrder_eq_of_order_eq hn, hnr, hwidth, wideValue]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hmod := (PrimeCusps.labelled_eq_orbit_iff (p := p) i γ).mp hγ.symm
  rcases hmod with h | h
  · have hm : γ 0 0 ≡ ((i.val + 1 : ℕ) : ℤ) [ZMOD p] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (by exact_mod_cast h)
    rw [bernoulli_congr (by omega : 0 < p) (k.val+1) hm]
    push_cast
    rfl
  · have hm : γ 0 0 ≡ -((i.val + 1 : ℕ) : ℤ) [ZMOD p] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (by exact_mod_cast h)
    rw [bernoulli_congr (by omega : 0 < p) (k.val+1) hm]
    push_cast
    rw [mul_neg, neg_div, bernoulli_fract_neg]

/-- At every remaining cusp the order is the exponent sum divided by twelve.
For an admissible product this common integer is precisely `s`. -/
theorem order_narrow (hp : 5 ≤ p) (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s)
    (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ))
    (P : Orbit p) (hP : P ∉ Set.range (PrimeCusps.labelled (p := p))) :
    MeromorphicFunction.order (ofCusp P) G = s := by
  obtain ⟨γ, rfl⟩ := (PrimeCusps.group p).cuspOrbitOfSL2Z_surjective P
  obtain ⟨n, hn, hnr⟩ := order_at_cusp hp e G hG γ
  have hz : (γ 0 0 : ZMod p) = 0 := by
    by_contra hh
    exact hP ((PrimeCusps.orbit_mem_range_labelled_iff (by omega : p ≠ 2) γ).mpr hh)
  have hterm (k : Idx p) : bernoulliFun 2
      (Int.fract (((k.val+1 : ℕ) : ℝ) * γ 0 0 / p)) / 2 = 1 / 12 := by
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hm' : (γ 0 0 : ℝ) = (p : ℝ)*m := by exact_mod_cast hm
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have ht : ((k.val+1 : ℕ) : ℝ) * γ 0 0 / p = (↑(((k.val+1 : ℕ) : ℤ)*m) : ℝ) := by
      rw [hm']
      push_cast
      field_simp
    rw [ht, Int.fract_intCast, bernoulliFun_two]
    norm_num
  have hsum : (∑ k, (e k : ℝ)) = 12 * (s : ℝ) := by exact_mod_cast ha.1
  have hw : width p γ = 1 := ite_eq_left hz
  have hns : (n : ℝ) = s := by
    simp only [hw, Nat.cast_one, one_mul, hterm, ← Finset.sum_mul, hsum] at hnr
    linarith
  have he : n = s := by exact_mod_cast hns
  rw [← he]
  exact hn

#print axioms order_at_cusp
#print axioms order_wide
#print axioms order_narrow

end
end X1191.PrimeSiegelOrders
