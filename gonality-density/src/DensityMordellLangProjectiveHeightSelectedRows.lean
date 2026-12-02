import DensityMordellLangDegreeCappedSelectedRows
import DensityMordellLangSliceCutNormalization

namespace GonalityDensity

open Matrix MvPolynomial Finset Height

/-- Rescaling generators by nonzero field scalars leaves their polynomial
ideal unchanged. -/
theorem ideal_span_range_smul_polynomials {k τ ι : Type*} [Field k]
    (F : ι → MvPolynomial τ k) (c : ι → k) (hc : ∀ i, c i ≠ 0) :
    Ideal.span (Set.range (fun i ↦ c i • F i)) = Ideal.span (Set.range F) := by
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    dsimp only
    rw [smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  · rintro _ ⟨i,rfl⟩
    have h : (c i)⁻¹ • (c i • F i) = F i := by
      rw [smul_smul,inv_mul_cancel₀ (hc i),one_smul]
    rw [← h,smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

/-- The selected-residue row estimate can be stated in terms of projective
heights of the original cuts, invariant under individual rescalings. -/
theorem exists_uniform_homogeneous_selected_rows_of_projective_cut_height
    {k σ ι : Type*} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {r : ℕ} (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (d : ι → ℕ) (_ : ∀ i, d i ≤ D)
        (F : ι → MvPolynomial (σ ⊕ Fin r) k) (_ : ∀ i, (F i).IsHomogeneous (d i)),
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))).radical →
      let R := MvPolynomial (Fin r) k
      let K := FractionRing R
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      let A := MvPolynomial σ K ⧸ I
      let x : σ ⊕ Fin r → A := Sum.elim (fun l ↦ Ideal.Quotient.mk I (X l))
        (fun l ↦ algebraMap K A (algebraMap R K (X l)))
      let H := ∑ i, (F i).logHeight
      ∀ (p : MaximalSpectrum A) {J : Type*} [Fintype J] (w : J → List (σ ⊕ Fin r)) (s : ℕ),
        (∀ j, (w j).length = s) →
        ∃ (m : Type) (_ : Fintype m) (N : Matrix m J k),
          (∀ i, Height.logHeightAff (N.row i) ≤ (s+2) * C * (1+H)) ∧
          ∀ c : J → k, N *ᵥ c = 0 ↔ Ideal.Quotient.mk p.asIdeal
            (∑ l, algebraMap R K (MvPolynomial.C (c l)) • ((w l).map x).prod) = 0 := by
  classical
  obtain ⟨C,hC,hRows⟩ := exists_uniform_homogeneous_selected_rows_of_degreeCap
    (k := k) (σ := σ) (ι := ι) (r := r) D
  let V (d : ι → Fin (D+1)) := Nat.card (CenterCoeffIndex (σ ⊕ Fin r) (fun i ↦ (d i).val))
  let B := 1 + ∑ d, V d
  refine ⟨C*B,mul_nonneg hC (by positivity),?_⟩
  intro d hd F hF hCenter R K I A x H p J _ w s hw
  have he (i : ι) : ∃ c : k, c ≠ 0 ∧
      Height.logHeightAff (fun u : (c • F i).support ↦ (c • F i).coeff u.val) ≤ (F i).logHeight := by
    by_cases hz : F i = 0
    · refine ⟨1,one_ne_zero,?_⟩
      rw [hz,smul_zero,MvPolynomial.logHeight_zero]
      exact (Height.logHeightAff_zero (ι := (0 : MvPolynomial (σ ⊕ Fin r) k).support)).le
    · obtain ⟨c,hc,_,hh⟩ := exists_scalar_normalized_polynomial_coefficients (F i) hz
      refine ⟨c,hc,?_⟩
      rw [show c • F i = MvPolynomial.C c * F i from smul_eq_C_mul _ _]
      exact hh.le
  choose c hc hNorm using he
  let G (i : ι) := c i • F i
  have hG (i : ι) : (G i).IsHomogeneous (d i) := by
    intro a ha
    apply hF i
    exact fun h ↦ ha (by simp [G,smul_eq_C_mul,h])
  have hCG (i : ι) : homogeneousProjectionCenterCut (G i) = c i • homogeneousProjectionCenterCut (F i) := by
    simp [homogeneousProjectionCenterCut,G,smul_eq_C_mul,sumAlgEquiv_C_inl]
  have hCenterG : Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
      (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (G i)))).radical := by
    simpa only [hCG, ideal_span_range_smul_polynomials _ _ hc] using hCenter
  have hIg : Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (G i))) = I := by
    let a (i : ι) := algebraMap R K (MvPolynomial.C (c i))
    have ha (i : ι) : a i ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (MvPolynomial.C_ne_zero.mpr (hc i))
    have hf (i : ι) : parameterFibreEquation (K := K) (G i) =
        a i • parameterFibreEquation (K := K) (F i) := parameterFibreEquation_smul _ _
    simpa only [hf] using
      ideal_span_range_smul_polynomials (fun i ↦ parameterFibreEquation (K := K) (F i)) a ha
  have h := hRows d hd G hG hCenterG
  dsimp only at h
  rw [hIg] at h
  obtain ⟨m,hm,N,hN,hExact⟩ := h p w s hw
  let L := CenterCoeffIndex (σ ⊕ Fin r) d
  letI : Fintype L := Fintype.ofFinite L
  let T (u : L) := (G u.1).coeff u.2.val
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ ↦ MvPolynomial.logHeight_nonneg _
  have hT (u : L) : Height.logHeight₁ (T u) ≤ H := by
    by_cases hz : T u = 0
    · rw [hz,Height.logHeight₁_zero]
      exact hH
    · exact ((Height.logHeight₁_le_logHeightAff _
        (⟨u.2.val,mem_support_iff.mpr hz⟩ : (G u.1).support)).trans (hNorm u.1)).trans
        (single_le_sum (f := fun i ↦ (F i).logHeight)
          (fun i _ ↦ MvPolynomial.logHeight_nonneg _) (mem_univ u.1))
  have hL : Fintype.card L ≤ B := by
    let d' (i : ι) : Fin (D+1) := ⟨d i, Nat.lt_succ_of_le (hd i)⟩
    rw [← Nat.card_eq_fintype_card]
    change V d' ≤ B
    exact (single_le_sum (f := V) (fun _ _ ↦ Nat.zero_le _) (mem_univ d')).trans (by dsimp [B]; omega)
  have ha : Height.logHeightAff T ≤ B*H := by
    refine (Height.logHeightAff_le_sum_logHeight₁ _).trans ?_
    have hsum := Finset.sum_le_sum (s := (univ : Finset L)) (g := fun _ ↦ H) (fun u _ ↦ hT u)
    exact hsum.trans (by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hH)
  have ha' : 1 + Height.logHeightAff T ≤ B * (1 + H) := by
    have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by dsimp [B]; omega)
    linarith
  refine ⟨m,hm,N,fun i ↦ (hN i).trans ?_,hExact⟩
  change (↑s+2)*C*(1+Height.logHeightAff T) ≤ (↑s+2)*(C*B)*(1+H)
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha' hC) (by positivity)

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_homogeneous_selected_rows_of_projective_cut_height
