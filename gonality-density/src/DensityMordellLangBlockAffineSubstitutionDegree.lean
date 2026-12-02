import DensityMordellLangLocalizedWeightedJetGap
import DensityMordellLangMacaulayBounds

/-! # Separate degrees survive affine substitution within each block -/

open Finset MvPolynomial Finsupp

namespace GonalityDensity

variable {k α β κ : Type*} [Field k] [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ]

private theorem weight_indicator_eq_monomialBlockDegree
    (b : α → κ) (m : α →₀ ℕ) (i : κ) :
    Finsupp.weight (fun j => if b j = i then 1 else 0) m = monomialBlockDegree b m i := by
  classical
  rw [Finsupp.weight_apply,monomialBlockDegree,Finset.sum_filter]
  change (∑ a ∈ m.support, m a • (if b a = i then 1 else 0 : ℕ)) = _
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : b a = i <;> simp [ha]

private theorem weighted_degree_pow (w : β → ℕ) (P : MvPolynomial β k) (n : ℕ) :
    (P^n).weightedTotalDegree w ≤ n * P.weightedTotalDegree w := by
  induction n with
  | zero => simp [weightedTotalDegree]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add_right ih _)

/-- Substitution by affine linear forms within each block preserves a given
bound on the degree of every monomial in that block independently. -/
theorem monomialBlockDegree_aeval_le_of_blockAffine
    (b : α → κ) (c : β → κ)
    (L : α → MvPolynomial β k) (Q : MvPolynomial α k) (R : κ → ℕ)
    (hL : ∀ a i, (L a).weightedTotalDegree (fun t => if c t = i then 1 else 0) ≤
      if b a = i then 1 else 0)
    (hQ : ∀ m ∈ Q.support, ∀ i, monomialBlockDegree b m i ≤ R i) :
    ∀ m ∈ (aeval L Q).support, ∀ i, monomialBlockDegree c m i ≤ R i := by
  classical
  intro m hm i
  rw [← weight_indicator_eq_monomialBlockDegree]
  let w : β → ℕ := fun t => if c t = i then 1 else 0
  apply (le_weightedTotalDegree w hm).trans
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  apply Finset.sup_le
  intro a ha
  obtain ⟨s,hs,hsa⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
  have hwt := le_weightedTotalDegree w hsa
  refine hwt.trans ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [MvPolynomial.algebraMap_eq]
  refine (weightedTotalDegree_mul_le _ _ _).trans ?_
  have hC : (C (Q.coeff s) : MvPolynomial β k).weightedTotalDegree w = 0 := by
    by_cases h : Q.coeff s = 0 <;> simp [weightedTotalDegree, support_C, h]
  rw [hC,zero_add]
  refine (weighted_degree_prod w _ _).trans ?_
  calc
    _ ≤ ∑ j : α, s j * (if b j = i then 1 else 0) := by
      exact Finset.sum_le_sum fun j _ =>
        (weighted_degree_pow w (L j) (s j)).trans (Nat.mul_le_mul_left _ (hL j i))
    _ = monomialBlockDegree b s i := by
      rw [← weight_indicator_eq_monomialBlockDegree, Finsupp.weight_apply,
        Finsupp.sum_fintype _ _ (by simp)]
      simp [mul_comm]
    _ ≤ R i := hQ s hs i

/-- Embedding an affine linear form into its own block spends at most one
degree in that block and zero in the others. -/
theorem weightedTotalDegree_rename_blockAffine
    {τ : κ → Type*} [∀ i, Fintype (τ i)] (i j : κ)
    (L : MvPolynomial (τ i) k) (hL : L.totalDegree ≤ 1) :
    (rename (Sigma.mk i) L).weightedTotalDegree
      (fun a : Σ i, τ i => if a.1 = j then 1 else 0) ≤ if i = j then 1 else 0 := by
  rw [weightedTotalDegree_rename_of_injective (e := Sigma.mk i) (Function.Embedding.sigmaMk i).injective]
  by_cases h : i = j
  · simp only [h,if_true,Function.comp_def]
    change L.weightedTotalDegree (1 : τ i → ℕ) ≤ 1
    simpa only [weightedTotalDegree_one] using hL
  · simp [h,weightedTotalDegree,Function.comp_def,Finsupp.weight_apply]

#print axioms monomialBlockDegree_aeval_le_of_blockAffine
#print axioms weightedTotalDegree_rename_blockAffine

end GonalityDensity
