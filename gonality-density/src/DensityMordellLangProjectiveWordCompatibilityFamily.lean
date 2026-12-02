import DensityMordellLangProjectiveWordCompatibility

namespace GonalityDensity

open AlgebraicGeometry MvPolynomial Finset Height Height.AdmissibleAbsValues Matrix

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

set_option maxHeartbeats 850000 in
/-- An arithmetic compatibility matrix for expanded original-coordinate
monomials and a polynomial frame. It tests every coefficient vector on the
actual product of the selected generic fields. Each factor contributes its
own word degree times the coefficient heights of its own original cuts. -/
theorem exists_uniform_projective_frame_cross_matrix_family {k : Type u}
    [Field k] [NumberField k]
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
      ∀ {I N W : Type u} [Fintype I] [Fintype N] [Fintype W],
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
  intro F hF hd L _ _ a ha A p hp hpd b hb I N W _ _ _ u v d e hu hv z val num word frame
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

#print axioms GonalityDensity.exists_uniform_projective_frame_cross_matrix_family
