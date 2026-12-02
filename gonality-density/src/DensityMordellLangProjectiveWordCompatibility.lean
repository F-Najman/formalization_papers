import DensityMordellLangOriginalConeWordTest
import DensityMordellLangProjectiveZeroLocus
import DensityMordellLangFrameCrossProductMatrix

/-! # The compatibility matrix at projective generic points of the selected factors -/

namespace GonalityDensity

open AlgebraicGeometry MvPolynomial Finset Height Height.AdmissibleAbsValues Matrix

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

private theorem homogeneous_word {k σ : Type*} [Field k] (w : List σ) :
    ((w.map (X : σ → MvPolynomial σ k)).prod).IsHomogeneous w.length := by
  induction w with
  | nil => exact isHomogeneous_one _ _
  | cons i w ih => simpa [Nat.add_comm] using (isHomogeneous_X k i).mul ih

private theorem word_div_prod {L σ : Type*} [Field L] (a : σ → L) (b : L) (w : List σ) :
    ((w.map (fun j ↦ a j / b)).prod) = ((w.map a).prod) / b^w.length := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ]; ring

/-- On an actual field-valued projective point the exact word test is
unchanged when each coordinate is divided by a common nonzero coordinate.
The component is its homogeneous prime and the height uses only the
original equations of the containing intersection. -/
theorem exists_uniform_projective_point_word_test {k σ ι : Type u}
    [Field k] [NumberField k] [Fintype σ] [Fintype ι] (r D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ι → MvPolynomial σ k,
      (∀ i, ∃ d ≤ D, (F i).IsHomogeneous d) →
      let I := Ideal.span (Set.range F)
      ringKrullDim (MvPolynomial σ k ⧸ I) = r →
      ∀ {L : Type u} [Field L] [Algebra k L] (a : σ → L) (ha : a ≠ 0),
      let p := (polynomialProjectivePointOver (k:=k) a ha (IsLocalRing.closedPoint L)).asHomogeneousIdeal.toIdeal
      I ≤ p → ringKrullDim (MvPolynomial σ k ⧸ p) = r →
      ∀ b : L, b ≠ 0 → ∀ {J : Type u} [Fintype J] (w : J → List σ) (s : ℕ), (∀ j, (w j).length = s) →
      ∃ (m : Type) (_ : Fintype m) (M : Matrix m J k),
        (∀ l, logHeightAff (M.row l) ≤ (s+2)*C*(1+∑ i, (F i).logHeight)) ∧
        ∀ c : J → k, M *ᵥ c = 0 ↔
          (∑ j, c j • ((w j).map (fun i ↦ a i / b)).prod) = 0 := by
  classical
  obtain ⟨C,hC,h⟩ := exists_uniform_original_cone_word_test (k:=k) (σ:=σ) (ι:=ι) r D
  refine ⟨C,hC,?_⟩
  intro F hF I hI L _ _ a ha p hp hpd b hb J _ w s hw
  let : p.IsPrime := (polynomialProjectivePointOver (k:=k) a ha (IsLocalRing.closedPoint L)).isPrime
  obtain ⟨m,hm,M,hM,hEq⟩ := h F hF hI p hp hpd w s hw
  refine ⟨m,hm,M,hM,fun c ↦ (hEq c).trans ?_⟩
  let P := ∑ j, c j • ((w j).map (X : σ → MvPolynomial σ k)).prod
  have hP : P.IsHomogeneous s := by
    apply IsHomogeneous.sum
    intro j _
    rw [smul_eq_C_mul]
    exact (hw j ▸ homogeneous_word (k:=k) (w j)).C_mul _
  rw [homogeneousForm_mem_pointPrime_iff a ha hP]
  have hev : aeval a P = ∑ j, c j • ((w j).map a).prod := by
    simp only [P,map_sum,map_smul,map_list_prod,List.map_map,Function.comp_def,aeval_X]
  simp only [hev,word_div_prod,hw,Algebra.smul_def,mul_div_assoc',← sum_div,
    div_eq_zero_iff,or_iff_left (pow_ne_zero s hb)]

set_option maxHeartbeats 850000 in
/-- An arithmetic compatibility matrix for expanded original-coordinate
monomials and a polynomial frame. It tests every coefficient vector on the
actual product of the selected generic fields. Each factor contributes its
own word degree times the coefficient heights of its own original cuts. -/
theorem exists_uniform_projective_frame_cross_matrix {k I N W : Type u}
    [Field k] [NumberField k] [Fintype I] [Fintype N] [Fintype W]
    {n : ℕ} (σ ι : Fin n → Type u) [∀ i, Fintype (σ i)] [∀ i, Fintype (ι i)]
    (r D : Fin n → ℕ) :
    ∃ C : Fin n → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ F : ∀ i, ι i → MvPolynomial (σ i) k,
      (∀ i j, ∃ d ≤ D i, (F i j).IsHomogeneous d) →
      (∀ i, ringKrullDim (MvPolynomial (σ i) k ⧸ Ideal.span (Set.range (F i))) = r i) →
      ∀ (L : Fin n → Type u) [∀ i, Field (L i)] [∀ i, Algebra k (L i)]
        (a : ∀ i, σ i → L i) (ha : ∀ i, a i ≠ 0),
      let A i := CommAlgCat.of k (L i)
      let p i := (polynomialProjectivePointOver (k:=k) (a i) (ha i) (IsLocalRing.closedPoint (L i))).asHomogeneousIdeal.toIdeal
      (∀ i, Ideal.span (Set.range (F i)) ≤ p i) →
      (∀ i, ringKrullDim (MvPolynomial (σ i) k ⧸ p i) = r i) →
      ∀ (b : ∀ i, L i), (∀ i, b i ≠ 0) →
      ∀ (u : ∀ i, N → List (σ i)) (v : ∀ i, W → List (σ i)) (d e : Fin n → ℕ),
      (∀ i j, (u i j).length = d i) → (∀ i j, (v i j).length = e i) →
      ∀ z : I → W → k,
      let val (i : Fin n) (w : List (σ i)) := (w.map (fun t ↦ a i t / b i)).prod
      let num (t : N) := ∏ i, finFieldTensorInclude k n A i (val i (u i t))
      let word (t : W) := ∏ i, finFieldTensorInclude k n A i (val i (v i t))
      let frame (j : I) := ∑ t, z j t • word t
      ∃ (R : Type u) (_ : Fintype R) (M : Matrix R (I × N) k),
        (∀ l, Height.logHeight (M.row l) ≤ totalWeight k * Real.log (Nat.card (N × W)) +
          (∑ i, (d i+e i+2)*C i*(1+∑ j, (F i j).logHeight)) + logHeightAff (fun j : I × W ↦ z j.1 j.2)) ∧
        ∀ c : I × N → k, M *ᵥ c = 0 ↔ ∀ i j,
          (∑ t, c (i,t) • num t) * frame j = (∑ t, c (j,t) • num t) * frame i := by
  classical
  choose C hC h using fun i ↦ exists_uniform_projective_point_word_test
    (k:=k) (σ:=σ i) (ι:=ι i) (r i) (D i)
  refine ⟨C,hC,?_⟩
  intro F hF hd L _ _ a ha A p hp hpd b hb u v d e hu hv z val num word frame
  let w (i : Fin n) (t : N × W) := u i t.1 ++ v i t.2
  have hw (i) (t : N × W) : (w i t).length = d i + e i := by simp [w,hu,hv]
  let H (i : Fin n) : ℝ := ((d i:ℝ)+e i+2)*C i*(1+∑ j, (F i j).logHeight)
  have ht (i) := h i (F i) (hF i) (hd i) (a i) (ha i) (hp i) (hpd i) (b i) (hb i)
    (w i) _ (hw i)
  obtain ⟨R,hR,M,hM,hEq⟩ := exists_finChartTensor_product_row_test A
    (fun i t ↦ val i (w i t)) H (fun i ↦ by simpa only [H,Nat.cast_add] using ht i)
  have hh (t : N × W) : (∏ i, finFieldTensorInclude k n A i (val i (w i t))) = num t.1 * word t.2 := by
    simp only [w,val,List.map_append,List.prod_append,map_mul,Finset.prod_mul_distrib,num,word]
  obtain ⟨B,hB,hTest⟩ := exists_matrix_testing_frame_crossProducts num word z M
    (fun c ↦ by simpa only [hh] using hEq c) _ hM
  exact ⟨_,inferInstance,B,hB,hTest⟩

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_projective_frame_cross_matrix
