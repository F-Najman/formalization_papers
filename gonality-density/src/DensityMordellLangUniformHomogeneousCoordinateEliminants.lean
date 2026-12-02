import DensityMordellLangUniformAffineProjectionLifts
import DensityMordellLangScaledMultiplicationEliminant
import DensityMordellLangScaledEliminantDegree
import DensityMordellLangScaledEliminantHeight

/-! # Uniform whole-fibre equations of every projection coordinate -/

namespace GonalityDensity

open Matrix MvPolynomial Finset Height
open scoped Nat

/-- Bounded affine cuts with empty centre at infinity give simultaneous bounded
annihilators for every complementary coordinate on the entire generic fibre.
In particular the same equations annihilate each selected generic residue. -/
theorem exists_uniform_affine_coordinate_eliminants
    {k σ ι : Type*} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {r : ℕ}
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) (S : ℕ) (hS : 1 ≤ S) :
    ∃ (B : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k),
      (∀ i, (F i).totalDegree ≤ d i) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (homogeneousComponent (d i) (F i))))).radical →
      (∀ i, (F i).support.card ≤ S) →
      let K := FractionRing (MvPolynomial (Fin r) k)
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      ∃ W : σ → MvPolynomial (Fin (r+1)) k, ∀ j,
        W j ≠ 0 ∧ (W j).totalDegree ≤ B ∧
        (W j).logHeight ≤ C₀ + C₁ * Height.logHeightAff
          (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val) ∧
        Polynomial.aeval (Ideal.Quotient.mk I (X j)) (normVariableMap (K := K) (W j)) = 0 := by
  classical
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  obtain ⟨N,hN⟩ := exists_uniform_affineProjectionMultiplicationLifts
    (k := k) (K := K) (σ := σ) (r := r) d D hd
  let J := criticalLowMonomials σ N
  let b := Fintype.card J
  let top := (Fintype.card σ).multichoose (N+1)
  let m := top + J.card
  let e := top * D
  let S' := 2 * ∏ _ : Fin r, (e+1)
  let Q : ℝ := totalWeight k * (Real.log m ! + m * Real.log S)
  let Q' : ℝ := totalWeight k * (Real.log b ! + b * (Real.log S' + Real.log 2))
  have hs' : 1 ≤ S' := by
    have hh : 1 ≤ ∏ _ : Fin r, (e+1) := Finset.one_le_prod (fun _ _ => by omega)
    dsimp [S']
    omega
  have hQ : 0 ≤ Q := by
    unfold Q
    exact mul_nonneg (by positivity) (add_nonneg
      (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos m))
      (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hS))))
  have hQ' : 0 ≤ Q' := by
    unfold Q'
    exact mul_nonneg (by positivity) (add_nonneg
      (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos b))
      (mul_nonneg (by positivity) (add_nonneg
        (Real.log_nonneg (by exact_mod_cast hs')) (Real.log_nonneg (by norm_num)))))
  refine ⟨b + r * (b*e), b*Q + Q', b*m, by positivity, by positivity, ?_⟩
  intro F hF hCenter hSF _ I
  let A := MvPolynomial σ K ⧸ I
  let u (j : J) : A := Ideal.Quotient.mk I (monomial j.val 1)
  let x (j : σ) : A := Ideal.Quotient.mk I (X j)
  obtain ⟨δ,M,hu,hδ,hMul,hdeg,hheight⟩ := hN F hF hCenter S hS hSF
  have hδ₀ : δ ≠ 0 := fun h ↦ hδ (by simp [h])
  let π := Fintype.linearCombination K u
  have hπ : Function.Surjective π :=
    LinearMap.range_eq_top.mp ((Fintype.range_linearCombination K u).trans hu)
  let : Module.Finite K A := Module.Finite.of_surjective π hπ
  let W (j : σ) :=
    (finSuccEquiv k r).symm ((M j).charpoly.comp (Polynomial.C δ * Polynomial.X))
  refine ⟨W, fun j => ?_⟩
  obtain ⟨hW,hVan⟩ := scaled_multiplication_eliminant_of_spanning δ hδ₀ (M j) (x j) u hu (hMul j)
  obtain ⟨hd0,hds⟩ := scaled_multiplication_eliminant_degreeOf_le δ (M j)
    (fun _ ↦ e) (fun t ↦ (hdeg t).1) (fun t ↦ (hdeg t).2 j)
  let E := weightedAuxiliaryBox (fun _ : Fin r ↦ e)
  let U := Option (J × J) × E
  let v (i : U) := (i.1.elim δ (fun a ↦ M j a.1 a.2)).coeff i.2.val
  have hv : Height.logHeightAff v ≤ Q + m * Height.logHeightAff
      (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val) := by
    have hh := hheight (fun i : U => i.2.val)
      (fun i => i.1.map (fun a => (j,a.1,a.2)))
    have heq : (fun i : U => ((i.1.map (fun a => (j,a.1,a.2))).elim δ
        (fun a ↦ M a.1 a.2.1 a.2.2)).coeff i.2.val) = v := by
      funext i
      rcases i with ⟨i,a⟩
      cases i <;> rfl
    rw [heq] at hh
    exact hh
  have he (f : R) (hf : ∀ t, f.degreeOf t ≤ e) (a : Fin r →₀ ℕ) :
      f.coeff a = 0 ∨ a ∈ E := by
    by_cases h : f.coeff a = 0
    · exact Or.inl h
    · exact Or.inr ((mem_weightedAuxiliaryBox _ _).mpr fun i ↦
        (le_degreeOf_of_mem_support i (mem_support_iff.mpr h)).trans (hf i))
  have hδv (a : Fin r →₀ ℕ) : δ.coeff a = 0 ∨ ∃ l, δ.coeff a = v l :=
    (he δ (fun t ↦ (hdeg t).1) a).imp_right fun h ↦ ⟨(none,⟨a,h⟩),rfl⟩
  have hMv (i l : J) (a : Fin r →₀ ℕ) :
      (M j i l).coeff a = 0 ∨ ∃ q, (M j i l).coeff a = v q :=
    (he (M j i l) (fun t ↦ (hdeg t).2 j i l) a).imp_right fun h ↦ ⟨(some (i,l),⟨a,h⟩),rfl⟩
  have hBound := logHeight_scaled_multiplication_eliminant_le δ (M j) v hδv hMv S' hs'
    (support_card_scaled_multiplication_pencil_entry_le δ (M j) (fun _ ↦ e)
      (fun t ↦ (hdeg t).1) (fun t ↦ (hdeg t).2 j))
  refine ⟨hW, ?_, ?_, hVan⟩
  · rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro a ha
    change a.degree ≤ _
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    refine add_le_add ((le_degreeOf_of_mem_support 0 ha).trans hd0) ?_
    calc
      _ ≤ ∑ t : Fin r, b*e := Finset.sum_le_sum (fun t _ =>
        (le_degreeOf_of_mem_support t.succ ha).trans (hds t))
      _ = _ := by simp
  · refine hBound.trans ?_
    calc
      _ ≤ (b : ℝ) * (Q + m * Height.logHeightAff
          (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val)) + Q' :=
        add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) le_rfl
      _ = _ := by ring

/-- The homogeneous version of the simultaneous whole-fibre bounds. -/
theorem exists_uniform_homogeneous_coordinate_eliminants
    {k σ ι : Type*} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {r : ℕ}
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) (S : ℕ) (hS : 1 ≤ S) :
    ∃ (B : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k),
      (∀ i, (F i).IsHomogeneous (d i)) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))).radical →
      (∀ i, (F i).support.card ≤ S) →
      let K := FractionRing (MvPolynomial (Fin r) k)
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      ∃ W : σ → MvPolynomial (Fin (r+1)) k, ∀ j,
        W j ≠ 0 ∧ (W j).totalDegree ≤ B ∧
        (W j).logHeight ≤ C₀ + C₁ * Height.logHeightAff
          (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val) ∧
        Polynomial.aeval (Ideal.Quotient.mk I (X j)) (normVariableMap (K := K) (W j)) = 0 := by
  obtain ⟨B,C₀,C₁,h₀,h₁,h⟩ :=
    exists_uniform_affine_coordinate_eliminants (k := k) (σ := σ) (r := r) d D hd S hS
  refine ⟨B,C₀,C₁,h₀,h₁,?_⟩
  intro F hF hCenter hSF
  apply h F (fun i => (hF i).totalDegree_le) ?_ hSF
  have he (i : ι) : homogeneousComponent (d i) (F i) = F i :=
    homogeneousComponent_eq_self (hF i)
  simpa only [he] using hCenter

#print axioms exists_uniform_affine_coordinate_eliminants
#print axioms exists_uniform_homogeneous_coordinate_eliminants

end GonalityDensity
