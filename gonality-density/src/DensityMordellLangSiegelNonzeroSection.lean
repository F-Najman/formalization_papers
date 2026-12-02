import DensityMordellLangAuxiliarySection
import TauCeti.NumberTheory.Height.Arakelov.KernelBasis
import TauCeti.NumberTheory.Height.Arakelov.Subspace.Bounds

/-! # Siegel's lemma for polynomial representatives that realize a nonzero section -/

open Matrix Module NumberField NumberField.InfinitePlace Height TauCeti Finset

namespace GonalityDensity

variable {k ι V : Type*} [Field k] [NumberField k] [Fintype ι]
  [AddCommGroup V] [Module k V]

/-- At least the dimension of the image many members of a spanning family
have nonzero image. Their heights alone can be used in the average. -/
private theorem exists_small_nonzero_image_of_height_sum {J : Type*} [Fintype J]
    (x : J → ι → k) (W : Submodule k (ι → k))
    (hspan : Submodule.span k (Set.range x) = W) (φ : (ι → k) →ₗ[k] V)
    (hpos : 0 < finrank k (W.map φ)) :
    ∃ j, φ (x j) ≠ 0 ∧ (finrank k (W.map φ) : ℝ)*Height.logHeight (x j) ≤
      ∑ l, Height.logHeight (x l) := by
  classical
  let S := univ.filter (fun j ↦ φ (x j) ≠ 0)
  have he : W.map φ = Submodule.span k (Set.range (fun j : S ↦ φ (x j.val))) := by
    rw [← hspan,Submodule.map_span,← Set.range_comp]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases hj : φ (x j) = 0
      · change φ (x j) ∈ _
        rw [hj]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨j,by simpa [S]⟩,rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨j.val,rfl⟩
  have hc : finrank k (W.map φ) ≤ S.card := by
    rw [he]; simpa [Set.finrank] using finrank_range_le_card (R := k) (fun j : S ↦ φ (x j.val))
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun j ↦ Height.logHeight (x j)) (card_pos.mp (hpos.trans_le hc))
  refine ⟨j,(mem_filter.mp hj).2,?_⟩
  calc (finrank k (W.map φ) : ℝ)*Height.logHeight (x j) ≤ S.card * Height.logHeight (x j) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
       _ ≤ ∑ l ∈ S, Height.logHeight (x l) := by
          simpa using sum_le_sum (s := S) (fun l hl ↦ hmin l hl)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)

/-- A subspace of polynomial representatives contains an integral vector
giving a nonzero realized section. The denominator in the average is the
dimension of the realized section space, even if some representatives of
the zero section occur among the coefficient vectors. -/
theorem exists_small_integral_representative_with_nonzero_image [LinearOrder ι]
    (W : Submodule k (ι → k)) (φ : (ι → k) →ₗ[k] V)
    (hpos : 0 < finrank k (W.map φ)) :
    ∃ z : ι → 𝓞 k, (fun i ↦ (z i : k)) ∈ W ∧ φ (fun i ↦ (z i : k)) ≠ 0 ∧
      (finrank k (W.map φ) : ℝ) * Height.logHeight (fun i ↦ (z i : k)) ≤
        (finrank k W : ℝ) * siegelNumberFieldTerm k +
          (finrank ℚ k : ℝ) * Real.log W.subspaceHeight := by
  classical
  obtain ⟨z,_,hspan,hmem,hprod⟩ := W.exists_linearIndependent_integerPoints_prod_absHeight_le
  let x (j : Fin (finrank k W)) := fun i ↦ (z j i : k)
  obtain ⟨j,hj,havg⟩ := exists_small_nonzero_image_of_height_sum x W hspan φ hpos
  refine ⟨z j,hmem j,hj,havg.trans ?_⟩
  let D : ℝ := finrank ℚ k
  let a := 2 / Real.pi
  let b := |(discr k : ℝ)|
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (finrank_pos : 0 < finrank ℚ k)
  have ha : 0 < a := div_pos two_pos Real.pi_pos
  have hb : 0 < b := abs_pos.mpr (by exact_mod_cast discr_ne_zero k)
  have hh := Real.log_le_log (Finset.prod_pos (fun i _ ↦ absoluteProjectiveTupleHeight_pos (x i))) hprod
  change Real.log (∏ i, absoluteProjectiveTupleHeight (x i)) ≤
    Real.log (a ^ (((finrank k W : ℝ) * nrComplexPlaces k) / D) *
       b ^ ((finrank k W : ℝ) / (2*D)) * W.subspaceHeight) at hh
  rw [Real.log_prod (fun i _ ↦ (absoluteProjectiveTupleHeight_pos (x i)).ne'),
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)).ne'
      (Submodule.subspaceHeight_pos W).ne',
    Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow ha,Real.log_rpow hb] at hh
  simp_rw [absoluteProjectiveTupleHeight_eq, Real.log_rpow (mulHeight_pos _),
    ← Height.logHeight_eq_log_mulHeight] at hh
  rw [← Finset.mul_sum] at hh
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr hD)).mp
  change D⁻¹ * (∑ l, Height.logHeight (x l)) ≤ _
  apply hh.trans_eq
  unfold siegelNumberFieldTerm
  change _ = D⁻¹*((finrank k W : ℝ)*(nrComplexPlaces k*Real.log a+Real.log b/2)+D*Real.log W.subspaceHeight)
  field_simp [hD.ne']

/-- Only linearly independent rows contribute to the coefficient cost of a
system of compatibility equations. This version allows redundant rows and
polynomial representatives of the zero section. -/
theorem exists_small_nonzero_section_of_row_height
    [LinearOrder ι] {m : Type*} [Fintype m] (A : Matrix m ι k)
    (φ : (ι → k) →ₗ[k] V) (hpos : 0 < finrank k ((LinearMap.ker A.mulVecLin).map φ))
    (H : ℝ) (hRow : ∀ i, arakelovLogHeight (A.row i) ≤ H) :
    ∃ z : ι → 𝓞 k, A *ᵥ (fun i ↦ (z i : k)) = 0 ∧ φ (fun i ↦ (z i : k)) ≠ 0 ∧
      (finrank k ((LinearMap.ker A.mulVecLin).map φ) : ℝ) * Height.logHeight (fun i ↦ (z i : k)) ≤
        (Fintype.card ι - A.rank : ℕ) * siegelNumberFieldTerm k + (A.rank : ℝ)*H := by
  classical
  let W := LinearMap.ker A.mulVecLin
  obtain ⟨z,hz,hφ,hzH⟩ := exists_small_integral_representative_with_nonzero_image W φ hpos
  refine ⟨z,hz,hφ,hzH.trans ?_⟩
  have hk : finrank k W = Fintype.card ι - A.rank := A.finrank_ker_mulVecLin
  rw [hk]
  apply add_le_add_right
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' k A.row
  let _ : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = A.rank :=
    (finrank_span_eq_card hli).symm.trans (hsp ▸ A.finrank_span_range_row)
  let d : ℝ := finrank ℚ k
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (finrank_pos : 0 < finrank ℚ k)
  have he : W.subspaceHeight = (Submodule.span k (Set.range (A.row ∘ a))).subspaceHeight := by
    rw [hsp]; exact Matrix.subspaceHeight_ker_mulVecLin A
  have hu := Submodule.subspaceHeight_span_range_le_prod_arakelovMulHeight_rpow (A.row ∘ a)
  have hl := Real.log_le_log (Submodule.subspaceHeight_pos _) hu
  rw [← he,Real.log_prod (fun j _ ↦ (Real.rpow_pos_of_pos (arakelovMulHeight_pos _) _).ne')] at hl
  simp_rw [Real.log_rpow (arakelovMulHeight_pos _), ← arakelovLogHeight_eq_log_arakelovMulHeight] at hl
  rw [← Finset.mul_sum] at hl
  change Real.log W.subspaceHeight ≤ d⁻¹ * _ at hl
  have hh : d * Real.log W.subspaceHeight ≤ ∑ j : κ, arakelovLogHeight ((A.row ∘ a) j) := by
    calc _ ≤ d*(d⁻¹*_) := mul_le_mul_of_nonneg_left hl hd.le
         _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  apply hh.trans
  simpa [hcard] using sum_le_sum (s := (univ : Finset κ)) (fun j _ ↦ hRow (a j))

end GonalityDensity

#print axioms GonalityDensity.exists_small_integral_representative_with_nonzero_image

#print axioms GonalityDensity.exists_small_nonzero_section_of_row_height
