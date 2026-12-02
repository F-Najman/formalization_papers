import DensityMordellLangProjectionChartRelations
import DensityMordellLangBlockAffineSubstitutionDegree

/-! # Evaluation of original multihomogeneous forms on two product charts -/

namespace GonalityDensity

open AlgebraicGeometry MvPolynomial Finset

universe u

variable {k : Type u} [Field k] {n : ℕ} {α : Fin n → Type u}
  [∀ i, Fintype (α i)]

/-- Splitting a monomial at its factor index gives its block degree. -/
theorem sigmaBlockExponent_degree (m : (Σ i, α i) →₀ ℕ) (i : Fin n) :
    (Finsupp.sigmaFinsuppEquivPiFinsupp m i).degree = monomialBlockDegree Sigma.fst m i := by
  classical
  have hw : Finsupp.weight (fun t : Σ i, α i ↦ if t.1 = i then 1 else 0) m = monomialBlockDegree Sigma.fst m i := by
    rw [Finsupp.weight_apply,monomialBlockDegree,Finset.sum_filter]
    change (∑ a ∈ m.support, m a • (if a.1 = i then 1 else 0 : ℕ)) = _
    exact Finset.sum_congr rfl (fun a _ ↦ by by_cases h : a.1 = i <;> simp [h])
  rw [← hw,Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by simp),Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [Finsupp.degree_eq_sum,Finsupp.sigmaFinsuppEquivPiFinsupp_apply]
  · intro j _ hj
    simp [hj]
  · simp

/-- Evaluation on the ordered tensor is a sum of products of the homogeneous
factor monomials. Both the coefficients and the block exponents are preserved. -/
theorem finChartTensor_aeval_eq_support_sum
    (A : Fin n → CommAlgCat.{u} k) (x : ∀ i, α i → A i)
    (P : MvPolynomial (Σ i, α i) k) :
    aeval (fun t : Σ i, α i ↦ finFieldTensorInclude k n A t.1 (x t.1 t.2)) P =
      ∑ m : P.support, P.coeff m.val • ∏ i, finFieldTensorInclude k n A i
        (aeval (x i) (monomial (Finsupp.sigmaFinsuppEquivPiFinsupp m.val i) (1:k))) := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  rw [Finset.sum_coe_sort P.support (fun m ↦ P.coeff m • ∏ i, finFieldTensorInclude k n A i
    (aeval (x i) (monomial (Finsupp.sigmaFinsuppEquivPiFinsupp m i) (1:k))))]
  apply Finset.sum_congr rfl
  intro m hm
  rw [aeval_monomial, Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fintype.prod_sigma]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [aeval_monomial,map_one,one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),map_prod]
  simp only [map_pow,Finsupp.sigmaFinsuppEquivPiFinsupp_apply]

/-- A multihomogeneous equation holds on one product chart exactly when it
holds on the other, provided each factor has the same homogeneous equations. -/
theorem finChartTensor_aeval_zero_iff_of_homogeneous_relations
    (A B : Fin n → CommAlgCat.{u} k) (x : ∀ i, α i → A i) (y : ∀ i, α i → B i)
    (h : ∀ i (R : MvPolynomial (α i) k) {d : ℕ}, R.IsHomogeneous d →
      (aeval (x i) R = 0 ↔ aeval (y i) R = 0))
    (P : MvPolynomial (Σ i, α i) k) (d : Fin n → ℕ)
    (hP : ∀ m ∈ P.support, ∀ i, monomialBlockDegree Sigma.fst m i = d i) :
    aeval (fun t : Σ i, α i ↦ finFieldTensorInclude k n A t.1 (x t.1 t.2)) P = 0 ↔
      aeval (fun t : Σ i, α i ↦ finFieldTensorInclude k n B t.1 (y t.1 t.2)) P = 0 := by
  classical
  rw [finChartTensor_aeval_eq_support_sum,finChartTensor_aeval_eq_support_sum]
  apply finChartTensor_relation_iff_of_factor_relations
  intro i c
  let M (m : P.support) : MvPolynomial (α i) k := monomial
    (Finsupp.sigmaFinsuppEquivPiFinsupp m.val i) 1
  let R := ∑ m : P.support, c m • M m
  have hR : R ∈ homogeneousSubmodule (α i) k (d i) :=
    Submodule.sum_mem _ (fun m _ ↦ Submodule.smul_mem _ _ (isHomogeneous_monomial _
      ((sigmaBlockExponent_degree m.val i).trans (hP _ m.property i))))
  simpa only [R,M,map_sum,map_smul] using h i R hR

/-- Multiplication of all coordinates in each factor by a scalar multiplies
a multihomogeneous form by the product of those scalars in its multidegree. -/
theorem aeval_sigmaBlock_scale {T : Type*} [CommRing T] [Algebra k T]
    (x : ∀ i, α i → T) (c : Fin n → T)
    (P : MvPolynomial (Σ i, α i) k) (d : Fin n → ℕ)
    (hP : ∀ m ∈ P.support, ∀ i, monomialBlockDegree Sigma.fst m i = d i) :
    aeval (fun t : Σ i, α i ↦ c t.1 * x t.1 t.2) P =
      (∏ i, c i ^ d i) * aeval (fun t : Σ i, α i ↦ x t.1 t.2) P := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  conv_rhs => rw [P.as_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),Fintype.prod_sigma]
  have hc (i : Fin n) : (∏ a : α i, c i ^ m ⟨i,a⟩) = c i ^ d i := by
    rw [Finset.prod_pow_eq_pow_sum,← hP m hm i,← sigmaBlockExponent_degree,
      Finsupp.degree_eq_sum]
    rfl
  simp_rw [mul_pow,Finset.prod_mul_distrib,hc]
  ring

omit [∀ i, Fintype (α i)] in
/-- Block degrees can also be expressed using the native weighted grading. -/
theorem sigmaBlockDegree_iff_weightedHomogeneous
    (P : MvPolynomial (Σ i, α i) k) (d : Fin n → ℕ) :
    (∀ m ∈ P.support, ∀ i, monomialBlockDegree Sigma.fst m i = d i) ↔
      ∀ i, P.IsWeightedHomogeneous (fun t ↦ if t.1 = i then 1 else 0) (d i) := by
  classical
  have he (m : (Σ i, α i) →₀ ℕ) (i : Fin n) :
      Finsupp.weight (fun t : Σ i, α i ↦ if t.1 = i then 1 else 0) m =
        monomialBlockDegree Sigma.fst m i := by
    rw [Finsupp.weight_apply,monomialBlockDegree,Finset.sum_filter]
    change (∑ a ∈ m.support, m a • (if a.1 = i then 1 else 0 : ℕ)) = _
    exact Finset.sum_congr rfl (fun a _ ↦ by by_cases h : a.1 = i <;> simp [h])
  exact ⟨fun h i m hm ↦ (he m i).trans (h m (mem_support_iff.mpr hm) i),
    fun h m hm i ↦ (he m i).symm.trans (h i (mem_support_iff.mp hm))⟩

set_option maxHeartbeats 1500000 in
/-- The nonvanishing of a numerator and all cross products identifying its
section with a frame transfer between genuine affine presentations. -/
theorem finChartTensor_numerator_frame_transport {J : Type*}
    (A B : Fin n → CommAlgCat.{u} k) (x : ∀ i, α i → A i) (y : ∀ i, α i → B i)
    (h : ∀ i (R : MvPolynomial (α i) k) {d : ℕ}, R.IsHomogeneous d →
      (aeval (x i) R = 0 ↔ aeval (y i) R = 0))
    (Q G : J → MvPolynomial (Σ i, α i) k) (d e : Fin n → ℕ)
    (hQ : ∀ j i, (Q j).IsWeightedHomogeneous (fun t ↦ if t.1 = i then 1 else 0) (d i))
    (hG : ∀ j i, (G j).IsWeightedHomogeneous (fun t ↦ if t.1 = i then 1 else 0) (e i)) :
    let f := aeval (fun t : Σ i, α i ↦ finFieldTensorInclude k n A t.1 (x t.1 t.2))
    let g := aeval (fun t : Σ i, α i ↦ finFieldTensorInclude k n B t.1 (y t.1 t.2))
    (∃ j, f (Q j) ≠ 0) → (∀ l j, f (Q l) * f (G j) = f (Q j) * f (G l)) →
      (∃ j, g (Q j) ≠ 0) ∧ (∀ l j, g (Q l) * g (G j) = g (Q j) * g (G l)) := by
  intro f g ⟨j,hj⟩ hcross
  have ht (P : MvPolynomial (Σ i, α i) k) (t : Fin n → ℕ)
      (hp : ∀ i, P.IsWeightedHomogeneous (fun a ↦ if a.1 = i then 1 else 0) (t i)) :
      f P = 0 ↔ g P = 0 := finChartTensor_aeval_zero_iff_of_homogeneous_relations
        A B x y h P t ((sigmaBlockDegree_iff_weightedHomogeneous P t).mpr hp)
  refine ⟨⟨j,mt (ht _ _ (hQ j)).mpr hj⟩,fun l j ↦ ?_⟩
  have hh := ht (Q l * G j - Q j * G l) (d + e) (fun i ↦
    ((hQ l i).mul (hG j i)).sub ((hQ j i).mul (hG l i)))
  simpa only [map_sub,map_mul,sub_eq_zero] using hh.mp (by
    simp only [map_sub,map_mul,sub_eq_zero,hcross l j])

end GonalityDensity

#print axioms GonalityDensity.finChartTensor_aeval_zero_iff_of_homogeneous_relations

#print axioms GonalityDensity.aeval_sigmaBlock_scale
#print axioms GonalityDensity.finChartTensor_numerator_frame_transport
