import X1191.SiegelDescent
import X1191.AnalyticDegree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian

/-! The normalized q-chart of Γ¹(191) and the orders of the descended modular units. -/

open Matrix Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup MulAction Subgroup OnePoint TauCeti
open _root_.UpperHalfPlane Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped MatrixGroups Manifold Topology

namespace X1191.IntrinsicCuspOrders
open CuspWidths CuspOrders SiegelOrders
noncomputable section

private instance : Fact (Nat.Prime 191) := ⟨by norm_num⟩
private instance : CuspCount.group.FiniteIndex := by
  unfold CuspCount.group gammaUpperOne
  infer_instance

def width (γ : SL(2, ℤ)) : ℕ := if (γ 0 0 : ZMod 191) = 0 then 1 else 191

private theorem period_iff (γ : SL(2,ℤ)) (m : ℤ) :
    γ * ModularGroup.T ^ m * γ⁻¹ ∈ CuspCount.group ↔ (width γ : ℤ) ∣ m := by
  rw [conjugate_translation_mem]
  by_cases hz : (γ 0 0 : ZMod 191) = 0 <;>
    simp [width, hz, ZMod.intCast_zmod_eq_zero_iff_dvd]

private def gen (γ : SL(2,ℤ)) := γ * ModularGroup.T ^ (width γ : ℤ) * γ⁻¹

private theorem gen_mem (γ : SL(2,ℤ)) : gen γ ∈ CuspCount.group :=
  (period_iff γ _).mpr dvd_rfl

private theorem image_gen (γ : SL(2,ℤ)) : sl2zToPSL2R (gen γ) =
    sl2zToPSL2R γ * upperRightHom (width γ : ℝ) * (sl2zToPSL2R γ)⁻¹ := by
  rw [gen, map_mul, map_mul, map_inv, UpperHalfPlane.sl2zToPSL2R_T_zpow, Int.cast_natCast]

private theorem stabilizer_pow {γ a : SL(2,ℤ)} (ha : a ∈ CuspCount.group)
    (hc : (γ⁻¹ * a * γ) 1 0 = 0) :
    ∃ k : ℤ, sl2zToPSL2R a = sl2zToPSL2R ((gen γ) ^ k) := by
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
  · exact False.elim (neg_translation_not_mem (p := 191) (by decide) γ m ha)

/-- A normalized cusp datum whose real width is the signed integral translation width. -/
def datum (γ : SL(2, ℤ)) : effectiveGroup.CuspDatum where
  cusp := sl2zToPSL2R γ • ∞
  scaling := (sl2zToPSL2R γ)⁻¹
  generator := ⟨sl2zToPSL2R (gen γ), Subgroup.mem_map_of_mem _ (gen_mem γ)⟩
  width := width γ
  width_pos := by unfold width; split <;> norm_num
  zpowers_generator := by
    refine le_antisymm ?_ ?_
    · rw [zpowers_le, mem_stabilizer_iff, Subgroup.smul_def, Subgroup.coe_mk,
        image_gen, mul_smul, mul_smul, inv_smul_smul, upperRightHom_smul_infty]
    · rintro ⟨_, a, ha, rfl⟩ hg
      have hc : (γ⁻¹ * a * γ) 1 0 = 0 := by
        rw [← sl2zToPSL2R_smul_infty_eq_infty_iff, map_mul, map_mul, map_inv, mul_smul,
          mul_smul, inv_smul_eq_iff]
        exact mem_stabilizer_iff.mp hg
      obtain ⟨k, hk⟩ := stabilizer_pow ha hc
      exact mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp [hk])⟩
  scaling_mul_generator_mul_inv := by
    rw [Subgroup.coe_mk, image_gen, inv_inv]
    simp [mul_assoc]

theorem datum_orbit (γ : SL(2,ℤ)) : (datum γ).cuspOrbit = CuspCount.group.cuspOrbitOfSL2Z γ :=
  Subtype.ext (by rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val]; rfl)

open Filter

/-- A finite meromorphic order at zero is recovered as a logarithmic limit. -/
theorem tendsto_log_norm_of_order {f : ℂ → ℂ} {n : ℤ} (hf : _root_.MeromorphicAt f 0)
    (hord : _root_.meromorphicOrderAt f 0 = n) :
    Tendsto (fun z ↦ Real.log ‖f z‖ / Real.log ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 (n : ℝ)) := by
  obtain ⟨g, hg, h0, he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hord
  have hlog := ((hg.continuousAt.tendsto.norm.log (norm_ne_zero_iff.mpr h0)).mono_left
    nhdsWithin_le_nhds).div_atBot (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  have hlim := hlog.add_const (n : ℝ)
  rw [zero_add] at hlim
  apply hlim.congr' 
  have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [he, hg.continuousAt.eventually_ne h0 |>.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin, hball] with z hz hgz hz0 hz1
  have hzn : z ≠ 0 := hz0
  have hlt : ‖z‖ < 1 := by simpa using hz1
  change Real.log ‖g z‖ / Real.log ‖z‖ + n = _
  simp only [hz, sub_zero, smul_eq_mul, norm_mul, norm_zpow]
  rw [Real.log_mul (zpow_ne_zero _ (norm_ne_zero_iff.mpr hzn)) (norm_ne_zero_iff.mpr hgz),
    Real.log_zpow]
  field_simp [Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.mpr hzn) hlt.ne]
  <;> ring

open TauCeti.Subgroup.CuspDatum

private theorem chart_evaluation (e : CuspOrders.Vector) (s : ℤ) (h : Admissible e s)
    (γ : SL(2,ℤ)) (τ : ℍ) :
    cuspExtension (datum γ) (product e) (Function.Periodic.qParam (width γ : ℝ) τ) =
      product e (γ • τ) := by
  have hinv (g : stabilizer effectiveGroup (datum γ).cusp) (z : ℍ) :
      product e (g • z) = product e z := by
    obtain ⟨a, ha, he⟩ := g.val.property
    change product e ((g.val.val : PSL(2,ℝ)) • z) = _
    rw [← he, _root_.UpperHalfPlane.sl2zToPSL2R_smul, product_invariant e s h a ha]
  have he := cuspExtension_coordinate (datum γ) (product e) hinv
    ((sl2zToPSL2R γ) • τ)
  rw [coordinate_apply] at he
  change cuspExtension (datum γ) _ (Function.Periodic.qParam (width γ : ℝ)
    (((sl2zToPSL2R γ)⁻¹ • (sl2zToPSL2R γ • τ) : ℍ) : ℂ)) = _ at he
  rw [inv_smul_smul] at he
  exact he.trans (congrArg (product e) (_root_.UpperHalfPlane.sl2zToPSL2R_smul γ τ))

/-- The integer matrix computes the intrinsic discrete valuation of the meromorphic function
on the compactified modular curve at every cusp. -/
theorem order_at_cusp (e : CuspOrders.Vector) (s : ℤ) (h : Admissible e s)
    (P : AnalyticDegree.Orbit) :
    MeromorphicFunction.order (ofCusp P) (meromorphicProduct e s h) =
      (AnalyticDegree.valuation e s P : WithTop ℤ) := by
  obtain ⟨γ, rfl⟩ := CuspCount.group.cuspOrbitOfSL2Z_surjective P
  let F := meromorphicProduct e s h
  let D := datum γ
  let f := cuspExtension D (product e)
  have hev (z : ℍ) : F.finitePart (ofQuotient (Quotient.mk _ z)) = product e z :=
    MeromorphicFunction.finitePart_of_eq_coe (meromorphicProduct_apply e s h z)
  have hh : _root_.MeromorphicAt f 0 :=
    (meromorphicAt_ofCusp_iff D hev).mp (F.meromorphicAt_finitePart _)
  have hc : MeromorphicFunction.order (ofCusp D.cuspOrbit) F = _root_.meromorphicOrderAt f 0 :=
    (MeromorphicFunction.order_apply _ _).trans (meromorphicOrderAt_ofCusp D hev)
  have hfin : _root_.meromorphicOrderAt f 0 ≠ ⊤ := hc ▸
    (MeromorphicFunction.order _).ne_top_iff.mpr (meromorphicProduct_ne_zero e s h)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hlim := (tendsto_log_norm_of_order hh hn.symm).comp
    (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty D.width_pos)
  have he (z : ℍ) : Real.log ‖Function.Periodic.qParam (width γ : ℝ) z‖ =
      qLog z / width γ := by
    simp [Function.Periodic.norm_qParam, qLog, Complex.norm_exp, Complex.mul_re, neg_mul]
  have hlim' : Tendsto (fun τ : ℍ ↦ Real.log ‖product e (γ • τ)‖ / (qLog τ / width γ))
      atImInfty (𝓝 (n : ℝ)) := by
    apply hlim.congr
    intro τ
    change Real.log ‖cuspExtension (datum γ) (product e)
      (Function.Periodic.qParam (width γ : ℝ) τ)‖ /
      Real.log ‖Function.Periodic.qParam (width γ : ℝ) τ‖ = _
    rw [chart_evaluation e s h, he]
  have hv := tendsto_nhds_unique hlim' (AnalyticDegree.product_hasOrders h γ)
  have hn' : n = AnalyticDegree.valuation e s (CuspCount.group.cuspOrbitOfSL2Z γ) := by
    exact_mod_cast hv
  rw [← datum_orbit γ]
  exact hc.trans (hn.symm.trans (congrArg ((↑) : ℤ → WithTop ℤ) (hn'.trans (by rw [datum_orbit]))))

#print axioms order_at_cusp

end
end X1191.IntrinsicCuspOrders
