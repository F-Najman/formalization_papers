import X1191.SiegelInvariance
import X1191.CuspCount
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Extension
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Holomorphic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Invariant

/-! Admissible Siegel products on the compactified analytic quotient by Γ¹(191). -/

open Asymptotics Filter Matrix UpperHalfPlane TauCeti TauCeti.ModularForm
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped MatrixGroups Manifold Topology

namespace X1191.SiegelOrders
open CuspOrders
noncomputable section

private instance : CuspCount.group.FiniteIndex := by
  unfold CuspCount.group CuspWidths.gammaUpperOne
  infer_instance

abbrev effectiveGroup := CuspCount.group.map sl2zToPSL2R

private theorem parameter_nonintegral (k : Idx) (m : Fin 2 → ℤ) :
    parameter k ≠ fun i ↦ (m i : ℝ) := by
  intro he
  have h := congrFun he 0
  change (label k : ℝ) / 191 = m 0 at h
  have hi : (label k : ℤ) = 191 * m 0 := by
    exact_mod_cast (show (label k : ℝ) = 191 * m 0 by linarith)
  have hb : ∀ j : Idx, 0 < label j ∧ label j < 191 := by decide +kernel
  obtain ⟨_, _⟩ := hb k
  omega

theorem mdifferentiable_product (e : Vector) : MDiff (product e) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr
    (f := fun z : ℂ ↦ ∏ i, siegelFunction (parameter i) z ^ e i)
    (DifferentiableOn.fun_finsetProd fun i _ ↦ (differentiableOn_siegelFunction _).zpow
      (.inl fun z hz ↦ siegelFunction_ne_zero (parameter_nonintegral i) hz)) fun z hz ↦ ?_
  simp [Function.comp_apply, ofComplex_apply_of_im_pos hz, product]

private theorem exists_growth {f : ℍ → ℂ} {L : ℝ}
    (hn : ∀ τ, f τ ≠ 0) (hl : Tendsto (fun τ ↦ Real.log ‖f τ‖ / qLog τ) atImInfty (𝓝 L))
    (w : ℝ) (hw : 0 < w) :
    ∃ k : ℤ, f =O[atImInfty] fun τ ↦ Real.exp (2 * Real.pi * k * τ.im / w) := by
  have ht : ∀ᶠ τ in atImInfty, L - 1 < Real.log ‖f τ‖ / qLog τ :=
    hl (Ioi_mem_nhds (show L - 1 < L from sub_lt_self _ zero_lt_one))
  let c := -(2 * Real.pi) * (L - 1)
  let k : ℤ := ⌈c * w / (2 * Real.pi)⌉
  have hc : c ≤ 2 * Real.pi * k / w := by
    rw [le_div_iff₀ hw, ← div_le_iff₀' (by positivity)]
    exact Int.le_ceil _
  refine ⟨k, IsBigO.of_bound 1 ?_⟩
  filter_upwards [ht] with τ hτ
  have hq : qLog τ = -(2 * Real.pi * τ.im) := by
    simp [qLog, Complex.norm_exp, Complex.mul_re]
  have hneg : -(2 * Real.pi * τ.im) < 0 :=
    neg_neg_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) τ.im_pos)
  rw [hq, lt_div_iff_of_neg hneg] at hτ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, ← Real.log_le_iff_le_exp
    (norm_pos_iff.mpr (hn τ))]
  calc
    _ ≤ c * τ.im := hτ.le.trans_eq (by dsimp [c]; ring)
    _ ≤ 2 * Real.pi * k / w * τ.im := mul_le_mul_of_nonneg_right hc τ.im_pos.le
    _ = _ := by ring

private theorem exists_meromorphicProduct (e : Vector) (s : ℤ) (h : Admissible e s) :
    ∃ F : MeromorphicFunction effectiveGroup.CompactifiedQuotient,
      ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = (product e τ : OnePoint ℂ) := by
  have hf := mdifferentiable_product e
  have hinv (g : effectiveGroup) (τ : ℍ) : product e (g • τ) = product e τ := by
    obtain ⟨γ, hγ, he⟩ := g.property
    change product e ((g : PSL(2,ℝ)) • τ) = _
    rw [← he, UpperHalfPlane.sl2zToPSL2R_smul, product_invariant e s h γ hγ]
  obtain ⟨F, hF, hpull⟩ := TauCeti.Fuchsian.exists_meromorphicAt_comp_ofQuotient hinv
    (fun τ ↦ meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hf)) (fun C ↦ by
      obtain ⟨γ, rfl⟩ := CuspCount.group.cuspOrbitOfSL2Z_surjective C
      obtain ⟨D, hD, hσ⟩ := (CuspCount.group.isCuspPoint_map_sl2zToPSL2R_smul_infty γ
        ).exists_cuspDatum (inv_smul_smul (sl2zToPSL2R γ) _)
      obtain ⟨k, hk⟩ := exists_growth (fun τ ↦ product_ne_zero e (γ • τ))
        (product_log_order e γ) D.width D.width_pos
      refine ⟨D, k, Subtype.ext ?_, .of_forall fun τ ↦ hf _, ?_⟩
      · rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hD]
      · simpa only [hσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul] using hk)
  refine ⟨MeromorphicFunction.ofMeromorphic hF, fun τ ↦ ?_⟩
  have hcont : ContinuousAt F (ofQuotient (Quotient.mk _ τ)) :=
    isOpenEmbedding_ofQuotient.continuousAt_iff.mp <| Continuous.continuousAt <|
      isQuotientMap_quotient_mk'.continuous_iff (g := F ∘ ofQuotient) |>.mpr <|
        hf.continuous.congr fun z ↦ (congrFun hpull z).symm
  rw [MeromorphicFunction.ofMeromorphic_apply_of_continuousAt hF hcont]
  exact congrArg ((↑) : ℂ → OnePoint ℂ) (congrFun hpull τ)

/-- The admissible product on the compact analytic modular curve for Γ¹(191). -/
def meromorphicProduct (e : Vector) (s : ℤ) (h : Admissible e s) :
    MeromorphicFunction effectiveGroup.CompactifiedQuotient :=
  (exists_meromorphicProduct e s h).choose

@[simp] theorem meromorphicProduct_apply (e : Vector) (s : ℤ) (h : Admissible e s) (τ : ℍ) :
    meromorphicProduct e s h (ofQuotient (Quotient.mk _ τ)) = (product e τ : OnePoint ℂ) :=
  (exists_meromorphicProduct e s h).choose_spec τ

theorem meromorphicProduct_ne_zero (e : Vector) (s : ℤ) (h : Admissible e s) :
    meromorphicProduct e s h ≠ 0 := by
  intro h0
  have he := MeromorphicFunction.finitePart_of_eq_coe (meromorphicProduct_apply e s h UpperHalfPlane.I)
  rw [h0, MeromorphicFunction.finitePart_zero, Pi.zero_apply] at he
  exact product_ne_zero _ _ he.symm

/-- The inverse is also finite everywhere on the open modular curve. -/
theorem inv_meromorphicProduct_apply (e : Vector) (s : ℤ) (h : Admissible e s) (τ : ℍ) :
    (meromorphicProduct e s h)⁻¹ (ofQuotient (Quotient.mk _ τ)) =
      ((product e τ)⁻¹ : ℂ) :=
  MeromorphicFunction.inv_apply_of_eq_coe (meromorphicProduct_apply e s h τ) (product_ne_zero e τ)

/-- The unit in the ring of meromorphic functions holomorphic away from the cusps. -/
def modularUnit (e : Vector) (s : ℤ) (h : Admissible e s) :
    (MeromorphicFunction.holomorphicSubalgebra
      (Set.range (ofQuotient (Γ := effectiveGroup))))ˣ where
  val := ⟨meromorphicProduct e s h, MeromorphicFunction.mem_holomorphicSubalgebra.mpr (by
    rintro _ ⟨⟨τ⟩, rfl⟩
    change meromorphicProduct e s h (ofQuotient (Quotient.mk _ τ)) ≠ _
    rw [meromorphicProduct_apply]
    simp)⟩
  inv := ⟨(meromorphicProduct e s h)⁻¹, MeromorphicFunction.mem_holomorphicSubalgebra.mpr (by
    rintro _ ⟨⟨τ⟩, rfl⟩
    change (meromorphicProduct e s h)⁻¹ (ofQuotient (Quotient.mk _ τ)) ≠ _
    rw [inv_meromorphicProduct_apply]
    simp)⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (meromorphicProduct_ne_zero e s h))
  inv_val := Subtype.ext (inv_mul_cancel₀ (meromorphicProduct_ne_zero e s h))

#print axioms meromorphicProduct
#print axioms meromorphicProduct_ne_zero
#print axioms modularUnit

end
end X1191.SiegelOrders
