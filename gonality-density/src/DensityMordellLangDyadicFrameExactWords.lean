import DensityMordellLangAdjacentBlockWords
import DensityMordellLangWeightedFrameGap
import DensityMordellLangDyadicFrameVeroneseWords

open Finset MvPolynomial Height
open scoped BigOperators

namespace GonalityDensity

variable {k α : Type*} [Field k] {n m : ℕ}

local notation "Var" => ((Fin m → α) ⊕ (Fin m → α))

/-- The shared term indices of the expanded products of adjacent laws. -/
abbrev dyadicFrameTermIndex [Fintype α] (P : Fin n → α → MvPolynomial Var k) (p : ℕ) :=
  ∀ i : Fin n, Fin p → coefficientSupportPool (P i)

/-- The original coordinates contributing to one block of a frame term. -/
noncomputable def dyadicFrameBlockWord [Fintype α] (P : Fin n → α → MvPolynomial Var k) (p : ℕ)
    (u : dyadicFrameTermIndex P p) (j : Fin (n+1)) : List α :=
  (List.ofFn (fun t : Fin p => adjacentBlockWord
    (fun i => leftVeroneseWord (monomialWord (u i t).val))
    (fun i => rightVeroneseWord (monomialWord (u i t).val)) j)).flatten

/-- Terms are kept separate, so every coefficient is an actual product
of the coefficients of the bounded adjacent laws. -/
noncomputable def dyadicFrameTermCoefficient [Fintype α] (P : Fin n → α → MvPolynomial Var k)
    (p : ℕ) (u : dyadicFrameTermIndex P p) (a : Fin n → α) : k :=
  ∏ i, ∏ t, (P i (a i)).coeff (u i t).val

theorem dyadicFrameBlockWord_length [Fintype α]
    (P : Fin n → α → MvPolynomial Var k) (r : Fin (n+1) → ℕ)
    (hL : ∀ i a, (P i a).IsWeightedHomogeneous (Sum.elim (fun _ => 1) (fun _ => 0)) (r i.succ))
    (hR : ∀ i a, (P i a).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) (r i.castSucc))
    (p : ℕ) (u : dyadicFrameTermIndex P p) (j : Fin (n+1)) :
    (dyadicFrameBlockWord P p u j).length = p * (adjacentFactorMultiplicity j * (m * r j)) := by
  apply length_flatten_ofFn_adjacentBlockWord _ _ (fun j => m * r j) _ _ j
  · intro t i
    rw [length_leftVeroneseWord, sum_monomialWord_weight,
      weight_coefficientSupportPool_eq (P i) _ _ (hL i) (u i t)]
  · intro t i
    rw [length_rightVeroneseWord, sum_monomialWord_weight,
      weight_coefficientSupportPool_eq (P i) _ _ (hR i) (u i t)]

theorem eval_dyadicFrame_eq_sum_blockWords [Fintype α]
    {R : Type*} [CommRing R] [Algebra k R]
    (P : Fin n → α → MvPolynomial Var k) (V : Fin (n+1) → α → R)
    (p : ℕ) (a : Fin n → α) :
    (∏ i : Fin n, (aeval (Sum.elim (fun w : Fin m → α => ∏ t, V i.succ (w t))
      (fun w : Fin m → α => ∏ t, V i.castSucc (w t))) (P i (a i)))^p) =
    ∑ u : dyadicFrameTermIndex P p,
      algebraMap k R (dyadicFrameTermCoefficient P p u a) *
        ∏ j, ((dyadicFrameBlockWord P p u j).map (V j)).prod := by
  classical
  rw [evaluation_prod_pow_eq_sum_coefficientProducts]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  simp_rw [dyadicFrame_monomial_eval]
  rw [Finset.prod_comm]
  set L := fun (t : Fin p) (i : Fin n) => leftVeroneseWord (monomialWord (u i t).val)
  set H := fun (t : Fin p) (i : Fin n) => rightVeroneseWord (monomialWord (u i t).val)
  simp_rw [prod_adjacentBlockWord V]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  unfold dyadicFrameBlockWord
  rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
  rfl

theorem logHeightAff_dyadicFrameTermCoefficient_le [NumberField k] [Fintype α]
    {J : Type*} [Finite J] (P : Fin n → α → MvPolynomial Var k)
    (p : ℕ) (u : J → dyadicFrameTermIndex P p) (a : J → Fin n → α)
    (B : Fin n → ℝ)
    (hB : ∀ i, logHeightAff (fun z : α × coefficientSupportPool (P i) =>
      (P i z.1).coeff z.2.val) ≤ B i) :
    logHeightAff (fun j => dyadicFrameTermCoefficient P p (u j) (a j)) ≤ ∑ i, p * B i :=
  logHeightAff_polynomialCoefficientProducts_le P B hB p (fun i t j => u j i t) (fun i j => a j i)


/-- For the bounded dyadic laws the total joint coefficient height is
the weighted sum over the actual factor blocks. -/
theorem logHeightAff_dyadicFrameTermCoefficient_le_adjacentWeights [NumberField k] [Fintype α]
    {J : Type*} [Finite J] (P : Fin n → α → MvPolynomial Var k)
    (p : ℕ) (u : J → dyadicFrameTermIndex P p) (a : J → Fin n → α)
    (r : Fin (n+1) → ℕ) (B : ℝ)
    (hB : ∀ i, logHeightAff (fun z : α × coefficientSupportPool (P i) =>
      (P i z.1).coeff z.2.val) ≤ B * ((4:ℝ)^r i.succ + 4^r i.castSucc)) :
    logHeightAff (fun j => dyadicFrameTermCoefficient P p (u j) (a j)) ≤
      (p * B) * ∑ i, (adjacentFactorMultiplicity i : ℝ) * (4:ℝ)^r i := by
  apply (logHeightAff_dyadicFrameTermCoefficient_le P p u a _ hB).trans_eq
  rw [sum_adjacentFactorMultiplicity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, add_comm ((4:ℝ)^r i.succ)]

/-- A fixed box bound on the support exponents gives a cardinal bound
uniform over the coefficient pool of all frame rows. -/
theorem card_coefficientSupportPool_le [Fintype α] {σ : Type*} [Fintype σ]
    (P : α → MvPolynomial σ k) (d : ℕ)
    (h : ∀ a : coefficientSupportPool P, ∀ j, a.val j ≤ d) :
    (coefficientSupportPool P).card ≤ (d+1)^Fintype.card σ := by
  classical
  let f (a : coefficientSupportPool P) (j : σ) : Fin (d+1) :=
    ⟨a.val j,Nat.lt_succ_of_le (h a j)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext j
    exact congrArg Fin.val (congrFun hab j)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    (Fintype.card_le_of_injective f hf)

theorem coefficientSupportPool_apply_le_of_bidegrees [Fintype α]
    (P : α → MvPolynomial Var k) (d₀ d₁ : ℕ)
    (h₀ : ∀ i, (P i).IsWeightedHomogeneous (Sum.elim (fun _ => 1) (fun _ => 0)) d₀)
    (h₁ : ∀ i, (P i).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) d₁)
    (a : coefficientSupportPool P) (i : Var) : a.val i ≤ max d₀ d₁ := by
  classical
  by_cases hi : i ∈ a.val.support
  · have hNonneg (w : Var → ℕ) :
        a.val i * w i ≤ Finsupp.weight w a.val := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      change a.val i * w i ≤ ∑ j ∈ a.val.support, a.val j * w j
      exact Finset.single_le_sum (f := fun j => a.val j * w j) (fun j _ => Nat.zero_le _) hi
    cases i with
    | inl i =>
      have hh := hNonneg (Sum.elim (fun _ => 1) (fun _ => 0))
      rw [weight_coefficientSupportPool_eq P _ _ h₀ a] at hh
      exact (by simpa only [Sum.elim_inl, Nat.mul_one] using hh : a.val (.inl i) ≤ d₀).trans (le_max_left _ _)
    | inr i =>
      have hh := hNonneg (Sum.elim (fun _ => 0) (fun _ => 1))
      rw [weight_coefficientSupportPool_eq P _ _ h₁ a] at hh
      exact (by simpa only [Sum.elim_inr, Nat.mul_one] using hh : a.val (.inr i) ≤ d₁).trans (le_max_right _ _)
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _


/-- Uniform cardinal bound for the full, unmerged list of frame terms. -/
theorem card_dyadicFrameTermIndex_le [Fintype α]
    (P : Fin n → α → MvPolynomial Var k) (p : ℕ) (r : Fin (n+1) → ℕ)
    (hL : ∀ i a, (P i a).IsWeightedHomogeneous (Sum.elim (fun _ => 1) (fun _ => 0)) (r i.succ))
    (hR : ∀ i a, (P i a).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) (r i.castSucc)) :
    Fintype.card (dyadicFrameTermIndex P p) ≤
      ∏ i : Fin n, (max (r i.succ) (r i.castSucc) + 1)^(p * Fintype.card Var) := by
  classical
  rw [Fintype.card_pi]
  apply Finset.prod_le_prod'
  intro i _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.mul_comm p, pow_mul]
  exact Nat.pow_le_pow_left (card_coefficientSupportPool_le (P i) _
    (coefficientSupportPool_apply_le_of_bidegrees _ _ _ (hL i) (hR i))) _

end GonalityDensity

#print axioms GonalityDensity.dyadicFrameBlockWord_length
#print axioms GonalityDensity.eval_dyadicFrame_eq_sum_blockWords
#print axioms GonalityDensity.logHeightAff_dyadicFrameTermCoefficient_le

#print axioms GonalityDensity.logHeightAff_dyadicFrameTermCoefficient_le_adjacentWeights
#print axioms GonalityDensity.coefficientSupportPool_apply_le_of_bidegrees

#print axioms GonalityDensity.card_dyadicFrameTermIndex_le
