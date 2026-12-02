import DensityMordellLangAffineHeightLocalProduct
import DensityMordellLangMonomialWords
import DensityMordellLangBoundedDyadicPairLawsOverExtensions
import DensityMordellLangMixedDeterminantCoefficientHeight

open Finset Height Height.AdmissibleAbsValues
open scoped BigOperators

namespace GonalityDensity

/-- Keeping a product's summands indexed by the chosen coefficient in
each factor gives the sum of the joint affine heights, with no extra
coefficient-height term from expanding the product. -/
theorem logHeightAff_coefficientProducts_le
    {k κ J : Type*} [Field k] [NumberField k] [Fintype κ] [Finite J]
    {I : κ → Type*} [∀ i, Finite (I i)] (x : ∀ i, I i → k)
    (b : ℕ) (u : ∀ i, Fin b → J → I i) :
    logHeightAff (fun j => ∏ i, ∏ t, x i (u i t j)) ≤
      ∑ i, b * logHeightAff (x i) := by
  let z (j : J) := ∏ i, ∏ t, x i (u i t j)
  have h (v : AbsoluteValue k ℝ) (j : J) :
      v (z j) ≤ ∏ i, max (⨆ c, v (x i c)) 1 ^ b := by
    rw [show z j = _ from rfl, map_prod]
    apply Finset.prod_le_prod₀
    · intro i _
      exact v.nonneg _
    · intro i _
      rw [map_prod]
      conv_rhs => rw [← Finset.card_fin b, ← Finset.prod_const]
      apply Finset.prod_le_prod₀
      · intro t _
        exact v.nonneg _
      · intro t _
        exact (coefficient_le_tupleSup v (x i) (Or.inr ⟨u i t j,rfl⟩)).trans
          (le_max_left _ _)
  have ht := logHeightAff_le_of_local_affineFactors_pow x z 1 le_rfl (fun _ => b)
    (fun v _ j => by simpa only [one_mul] using h v j) (fun v j => h v.val j)
  simpa only [Real.log_one, mul_zero, zero_add] using ht


open MvPolynomial

/-- All rows of a polynomial family can use the same finite coefficient
indices. -/
noncomputable def coefficientSupportPool {k σ I : Type*} [CommSemiring k] [Fintype I]
    (P : I → MvPolynomial σ k) : Finset (σ →₀ ℕ) := by
  classical
  exact Finset.univ.biUnion fun i => (P i).support

theorem mem_coefficientSupportPool {k σ I : Type*} [CommSemiring k] [Fintype I]
    (P : I → MvPolynomial σ k) {a : σ →₀ ℕ} :
    a ∈ coefficientSupportPool P ↔ ∃ i, a ∈ (P i).support := by
  classical
  simp [coefficientSupportPool]

/-- Expand a product of equal powers with coefficients kept as literal
products of selected coefficients. The monomial exponents are shared
across the frame rows. -/
theorem evaluation_prod_pow_eq_sum_coefficientProducts
    {k σ κ I R : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]
    [Fintype κ] [DecidableEq κ] [Fintype I] (P : κ → I → MvPolynomial σ k)
    (x : κ → σ → R) (a : κ → I) (b : ℕ) :
    let S (i : κ) := coefficientSupportPool (P i)
    ∏ i, (aeval (x i) (P i (a i)))^b =
      ∑ u : ∀ i, Fin b → (S i),
        (algebraMap k R (∏ i, ∏ t, (P i (a i)).coeff ((u i t).val))) *
          ∏ i, ∏ t, ((u i t).val).prod (fun j e => (x i j)^e) := by
  classical
  let S (i : κ) := coefficientSupportPool (P i)
  let term (i : κ) (t : σ →₀ ℕ) :=
    algebraMap k R ((P i (a i)).coeff t) * (t.prod fun j e => (x i j)^e)
  have he (i : κ) : aeval (x i) (P i (a i)) = ∑ t : S i, term i t.val := by
    calc
      _ = ∑ t ∈ (P i (a i)).support, term i t := by
        conv_lhs => rw [(P i (a i)).as_sum]
        rw [map_sum]
        exact Finset.sum_congr rfl fun t _ => aeval_monomial _ _ _
      _ = ∑ t ∈ S i, term i t :=
        Finset.sum_subset
          (fun t ht => (mem_coefficientSupportPool (P i)).mpr ⟨a i,ht⟩)
          (fun t _ hn => by simp [term, notMem_support_iff.mp hn])
      _ = _ := ((S i).sum_attach (term i)).symm
  have he' (i : κ) : (aeval (x i) (P i (a i)))^b =
      ∑ u : Fin b → S i, ∏ t, term i (u t).val := by
    calc
      _ = ∏ _ : Fin b, ∑ t : S i, term i t.val := by rw [he i]; simp
      _ = _ := by rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [Finset.prod_congr rfl fun i _ => he' i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro u _
  simp only [term, map_prod, Finset.prod_mul_distrib]


/-- For the explicit expansion of the frame pattern, a joint height
bound on each adjacent law contributes linearly in the number of copies. -/
theorem logHeightAff_polynomialCoefficientProducts_le
    {k σ κ I J : Type*} [Field k] [NumberField k]
    [Fintype κ] [Fintype I] [Finite J]
    (P : κ → I → MvPolynomial σ k) (B : κ → ℝ)
    (hB : ∀ i, logHeightAff (fun z : I × coefficientSupportPool (P i) =>
      (P i z.1).coeff z.2.val) ≤ B i)
    (b : ℕ) (u : ∀ i, Fin b → J → coefficientSupportPool (P i))
    (a : κ → J → I) :
    logHeightAff (fun j => ∏ i, ∏ t, (P i (a i j)).coeff (u i t j).val) ≤
      ∑ i, b * B i := by
  refine (logHeightAff_coefficientProducts_le
    (fun i (z : I × coefficientSupportPool (P i)) => (P i z.1).coeff z.2.val)
    b (fun i t j => (a i j, u i t j))).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hB i) (Nat.cast_nonneg _)


/-- The expanded word of a monomial retains the exact weighted degree. -/
theorem sum_monomialWord_weight {σ : Type*} (a : σ →₀ ℕ) (w : σ → ℕ) :
    ((monomialWord a).map w).sum = Finsupp.weight w a := by
  classical
  unfold monomialWord
  simp only [List.map_flatten, List.sum_flatten, List.map_map, Finsupp.weight_apply, Finsupp.sum]
  rw [← Finset.sum_map_toList]
  congr 1
  apply List.map_congr_left
  intro j _
  simp

/-- Every coefficient index in the shared pool has the required weighted
degree, even when it happens to evaluate to zero in another row. -/
theorem weight_coefficientSupportPool_eq {k σ I : Type*} [CommSemiring k] [Fintype I]
    (P : I → MvPolynomial σ k) (w : σ → ℕ) (d : ℕ)
    (hP : ∀ i, (P i).IsWeightedHomogeneous w d) (a : coefficientSupportPool P) :
    Finsupp.weight w a.val = d := by
  obtain ⟨i,hi⟩ := (mem_coefficientSupportPool P).mp a.property
  exact hP i (mem_support_iff.mp hi)

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_coefficientProducts_le

#print axioms GonalityDensity.evaluation_prod_pow_eq_sum_coefficientProducts

#print axioms GonalityDensity.logHeightAff_polynomialCoefficientProducts_le

#print axioms GonalityDensity.sum_monomialWord_weight
