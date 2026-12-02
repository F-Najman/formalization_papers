import DensityMordellLangBalancedPrimitiveProjection
import Mathlib.Algebra.MvPolynomial.Supported

/-! # Small-weight coordinates disappear from the primitive equation -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] {r : ℕ}

/-- The local lower bound cancels the product over all transverse
coordinates, leaving the ratio of a parameter budget to the retained
coordinate budget. This applies to the actual local intersection length. -/
theorem balanced_projection_after_multiplicity
    (v : σ) (w : σ → ℕ) (δ : Fin r → ℕ) (L M e : ℕ) (h μ : ℝ)
    (F : MvPolynomial (Fin (r+1)) k) (hw : ∀ i, 0 < w i)
    (hmul : μ * (∏ i, (w i : ℝ)) ≤ e)
    (hF : BalancedPrimitiveProjectionBounds v w δ L M h e F) :
    let n := Fintype.card σ
    let C : ℝ := (2*n^2 : ℕ)
    let Q := totalWeight k
    let d : ℝ := Module.finrank ℚ k
    (∀ j : Fin r, μ * w v * F.degreeOf j.succ ≤ C^(n-1) * δ j) ∧
      μ * F.degreeOf 0 ≤ C^n ∧
      μ * w v * F.logHeight ≤ C^(n-1) *
        (h + Q*(Real.log 3 + Real.log (2*M+1)) + d*2*Real.log 2*(∑ j, δ j : ℕ)) +
        C^n*L*((Q+d*2)*Real.log 2) := by
  classical
  intro n C Q d
  let W : ℝ := ∏ j ∈ univ.erase v, (w j : ℝ)
  let WN := ∏ j ∈ univ.erase v, w j
  have hwpos : 0 < W := Finset.prod_pos fun i _ ↦ by exact_mod_cast hw i
  have hW : (WN : ℝ) = W := by simp [WN,W]
  have hwv : 0 < (w v : ℝ) := by exact_mod_cast hw v
  have hp : ∏ j, (w j : ℝ) = W * w v := (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
  have hm : μ*(W*w v) ≤ e := hp ▸ hmul
  obtain ⟨hpdeg,hy,hht⟩ := hF
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · have hb : (e:ℝ)*F.degreeOf j.succ ≤ C^(n-1)*WN*δ j := by dsimp [C,n]; exact_mod_cast hpdeg j
    rw [hW] at hb
    apply (mul_le_mul_iff_right₀ hwpos).mp
    calc W * (μ*w v*F.degreeOf j.succ) = (μ*(W*w v))*F.degreeOf j.succ := by ring
         _ ≤ (e:ℝ)*F.degreeOf j.succ := mul_le_mul_of_nonneg_right hm (by positivity)
         _ ≤ _ := hb.trans_eq (by ring)
  · have hprod : 0 < ∏ i, (w i : ℝ) := by rw [hp]; positivity
    have hb : (e:ℝ)*F.degreeOf 0 ≤ C^n*∏ i, (w i : ℝ) := by dsimp [C,n]; exact_mod_cast hy
    apply (mul_le_mul_iff_right₀ hprod).mp
    calc (∏ i, (w i : ℝ))*(μ*F.degreeOf 0) = (μ*(∏ i, (w i : ℝ)))*F.degreeOf 0 := by ring
         _ ≤ (e:ℝ)*F.degreeOf 0 := mul_le_mul_of_nonneg_right hmul (by positivity)
         _ ≤ _ := hb.trans_eq (by ring)
  · apply (mul_le_mul_iff_right₀ hwpos).mp
    change (e:ℝ)*F.logHeight ≤ C^(n-1)*WN*_ + C^n*L*WN*_ at hht
    rw [hW] at hht
    calc W * (μ*w v*F.logHeight) = (μ*(W*w v))*F.logHeight := by ring
         _ ≤ (e:ℝ)*F.logHeight := mul_le_mul_of_nonneg_right hm F.logHeight_nonneg
         _ ≤ _ := hht.trans_eq (by ring)

/-- A sufficiently small parameter budget forces exact independence from
that parameter. -/
theorem projection_degree_zero_of_weight_gap
    (v : σ) (w : σ → ℕ) (δ : Fin r → ℕ) (L M e : ℕ) (h μ : ℝ)
    (F : MvPolynomial (Fin (r+1)) k) (hw : ∀ i, 0 < w i)
    (hmul : μ * (∏ i, (w i : ℝ)) ≤ e)
    (hF : BalancedPrimitiveProjectionBounds v w δ L M h e F) (j : Fin r)
    (hgap : (((2*Fintype.card σ^2 : ℕ) : ℝ)^(Fintype.card σ-1)) * δ j < μ*w v) :
    F.degreeOf j.succ = 0 := by
  obtain ⟨hd,-,-⟩ := balanced_projection_after_multiplicity v w δ L M e h μ F hw hmul hF
  by_contra hn
  have hone : (1:ℝ) ≤ F.degreeOf j.succ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpos : 0 ≤ μ*w v := le_of_lt (lt_of_le_of_lt (by positivity) hgap)
  have hle : μ*w v ≤ μ*w v*F.degreeOf j.succ := by simpa using mul_le_mul_of_nonneg_left hone hpos
  exact hgap.not_ge (hle.trans (hd j))

/-- The equation descends to a polynomial in the retained coordinate and
only those projection parameters whose budgets meet the threshold. -/
theorem exists_equation_on_large_parameter_blocks
    (v : σ) (w : σ → ℕ) (δ : Fin r → ℕ) (L M e : ℕ) (h μ : ℝ)
    (F : MvPolynomial (Fin (r+1)) k) (hw : ∀ i, 0 < w i)
    (hmul : μ * (∏ i, (w i : ℝ)) ≤ e)
    (hF : BalancedPrimitiveProjectionBounds v w δ L M h e F) :
    let n := Fintype.card σ
    let C : ℝ := (2*n^2 : ℕ)
    let S : Set (Fin (r+1)) := insert 0 (Fin.succ '' {j : Fin r | μ*w v ≤ C^(n-1)*δ j})
    ∃ G : MvPolynomial S k, MvPolynomial.rename Subtype.val G = F := by
  classical
  intro n C S
  apply exists_rename_eq_of_vars_subset_range F Subtype.val Subtype.val_injective
  intro i hi
  rw [Subtype.range_coe_subtype]
  change i ∈ S
  revert hi
  refine Fin.cases (fun _ ↦ Set.mem_insert _ _) (fun j hj ↦ ?_) i
  apply Set.mem_insert_of_mem
  apply Set.mem_image_of_mem Fin.succ
  change μ*w v ≤ C^(n-1)*δ j
  by_contra! hgap
  exact (mem_vars_iff_degreeOf_ne_zero.mp hj)
    (projection_degree_zero_of_weight_gap v w δ L M e h μ F hw hmul hF j hgap)

end GonalityDensity

#print axioms GonalityDensity.balanced_projection_after_multiplicity
#print axioms GonalityDensity.projection_degree_zero_of_weight_gap

#print axioms GonalityDensity.exists_equation_on_large_parameter_blocks
