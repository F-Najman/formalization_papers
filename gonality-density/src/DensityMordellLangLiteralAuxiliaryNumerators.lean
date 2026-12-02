import DensityMordellLangNativeDyadicAuxiliaryMatrix
import DensityMordellLangAffineHeightLocalProduct
import DensityMordellLangNativeSymmetricMonomial

open Finset MvPolynomial Height Height.AdmissibleAbsValues
open scoped BigOperators

namespace GonalityDensity

universe u

variable {k α I J₀ : Type*} [Field k] [NumberField k] [Fintype α]
  {n N : ℕ} (d : Fin (n+1) → ℕ) (idx : Fin (N+2) ≃ α)

set_option quotPrecheck false in
local notation "A" => (∀ i : Fin (n+1), Sym (Fin (N+2)) (d i))
set_option quotPrecheck false in
local notation "Σv" => (Σ _ : Fin (n+1), α)

/-- The literal exponent vector of a native column, in its original
block coordinates. -/
noncomputable def nativeNumeratorExponent (a : A) : Σv →₀ ℕ := by
  classical
  exact nativeSymmetricMonomialExponent (fun i => Sym.map idx (a i))

theorem nativeNumeratorExponent_injective : Function.Injective (nativeNumeratorExponent d idx) := by
  classical
  intro a b hab
  have he := nativeSymmetricMonomialExponent_injective hab
  funext i
  exact Sym.map_injective idx.injective _ (congrFun he i)

theorem blockDegree_nativeNumeratorExponent_eq (a : A) (i : Fin (n+1)) :
    monomialBlockDegree Sigma.fst (nativeNumeratorExponent d idx a) i = d i := by
  classical
  exact nativeSymmetricMonomialExponent_blockDegree (fun i => Sym.map idx (a i)) i

private theorem weightedDegree_eq_blockDegree (b : Σv →₀ ℕ) (i : Fin (n+1)) :
    Finsupp.weight (fun q : Σv => if q.1 = i then 1 else 0) b =
      monomialBlockDegree Sigma.fst b i := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum, monomialBlockDegree, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : q.1 = i <;> simp [h]

/-- Write the reduced normalized numerator tuple as literal
multihomogeneous polynomials. Because the retained columns are embedded,
each coefficient appears in a distinct frame and monomial position. -/
noncomputable def literalAuxiliaryNumerator [Fintype J₀]
    (a : J₀ ↪ I × A) (z : J₀ → k) (f : I) : MvPolynomial Σv k := by
  classical
  exact ∑ j, if (a j).1 = f then monomial (nativeNumeratorExponent d idx (a j).2) (z j) else 0

@[simp] theorem coeff_literalAuxiliaryNumerator_atColumn [Fintype J₀]
    (a : J₀ ↪ I × A) (z : J₀ → k) (j : J₀) :
    (literalAuxiliaryNumerator d idx a z (a j).1).coeff (nativeNumeratorExponent d idx (a j).2) = z j := by
  classical
  rw [literalAuxiliaryNumerator, coeff_sum, Fintype.sum_eq_single j]
  · simp
  intro t ht
  by_cases hh : (a t).1 = (a j).1
  · have hne : nativeNumeratorExponent d idx (a t).2 ≠ nativeNumeratorExponent d idx (a j).2 := by
      intro he
      exact ht (a.injective (Prod.ext hh (nativeNumeratorExponent_injective d idx he)))
    simp [hh, coeff_monomial, hne]
  · simp [hh]

theorem coeff_literalAuxiliaryNumerator_eq_zero_or_selected [Fintype J₀]
    (a : J₀ ↪ I × A) (z : J₀ → k) (f : I) (b : Σv →₀ ℕ) :
    (literalAuxiliaryNumerator d idx a z f).coeff b = 0 ∨
      ∃ j, (a j).1 = f ∧ nativeNumeratorExponent d idx (a j).2 = b ∧
        (literalAuxiliaryNumerator d idx a z f).coeff b = z j := by
  classical
  by_cases h : ∃ j, (a j).1 = f ∧ nativeNumeratorExponent d idx (a j).2 = b
  · obtain ⟨j,hj,hb⟩ := h
    exact Or.inr ⟨j,hj,hb,by rw [← hj, ← hb, coeff_literalAuxiliaryNumerator_atColumn]⟩
  · apply Or.inl
    rw [literalAuxiliaryNumerator, coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : (a j).1 = f
    · have hne : nativeNumeratorExponent d idx (a j).2 ≠ b := fun he => h ⟨j,hj,he⟩
      simp [hj, coeff_monomial, hne]
    · simp [hj]

theorem literalAuxiliaryNumerator_isWeightedHomogeneous [Fintype J₀]
    (a : J₀ ↪ I × A) (z : J₀ → k) (f : I) (i : Fin (n+1)) :
    (literalAuxiliaryNumerator d idx a z f).IsWeightedHomogeneous
      (fun q : Σv => if q.1 = i then 1 else 0) (d i) := by
  classical
  unfold literalAuxiliaryNumerator
  apply IsWeightedHomogeneous.sum _ _ _
  intro j _
  split
  · apply isWeightedHomogeneous_monomial
    rw [weightedDegree_eq_blockDegree,blockDegree_nativeNumeratorExponent_eq]
  · exact isWeightedHomogeneous_zero _ _ _

theorem logHeightAff_literalAuxiliaryNumerator_coefficients_le [Fintype J₀]
    {T : Type*} [Finite T] (a : J₀ ↪ I × A) (z : J₀ → k) (f : T → I) (b : T → Σv →₀ ℕ) :
    logHeightAff (fun j => (literalAuxiliaryNumerator d idx a z (f j)).coeff (b j)) ≤ logHeightAff z := by
  let zz (j : T) := (literalAuxiliaryNumerator d idx a z (f j)).coeff (b j)
  have he (v : AbsoluteValue k ℝ) (j : T) : v (zz j) ≤ max (⨆ i, v (z i)) 1 := by
    have hh := coeff_literalAuxiliaryNumerator_eq_zero_or_selected d idx a z (f j) (b j)
    exact (coefficient_le_tupleSup v z (hh.imp id (fun ⟨i,_,_,hi⟩ => ⟨i,hi⟩))).trans
      (le_max_left _ _)
  have ht := logHeightAff_le_of_local_affineFactors_pow
    (κ := Unit) (I := fun _ => J₀) (fun _ => z) zz 1 le_rfl (fun _ => 1)
    (fun v _ j => by simpa only [Fintype.prod_unique, pow_one, one_mul] using he v j)
    (fun v j => by simpa only [Fintype.prod_unique, pow_one] using he v.val j)
  simpa only [Real.log_one, mul_zero, zero_add, Fintype.sum_unique, Nat.cast_one, one_mul] using ht

theorem exists_coeff_one_literalAuxiliaryNumerator [Fintype J₀]
    (a : J₀ ↪ I × A) (z : J₀ → k) (hz : ∃ i, z i = 1) :
    ∃ (f : I) (b : Σv →₀ ℕ), b ∈ (literalAuxiliaryNumerator d idx a z f).support ∧
      (literalAuxiliaryNumerator d idx a z f).coeff b = 1 := by
  obtain ⟨i,hi⟩ := hz
  have he := (coeff_literalAuxiliaryNumerator_atColumn d idx a z i).trans hi
  exact ⟨(a i).1,nativeNumeratorExponent d idx (a i).2,mem_support_iff.mpr (he.symm ▸ one_ne_zero),he⟩


/-- Evaluation of the literal numerators uses exactly the indexed
coefficient combination in the native chart. -/
theorem aeval_literalAuxiliaryNumerator [Fintype J₀] [DecidableEq I] {T : Type*} [CommRing T] [Algebra k T]
    (V : Σv → T) (a : J₀ ↪ I × A) (z : J₀ → k) (f : I) :
    aeval V (literalAuxiliaryNumerator d idx a z f) =
      ∑ j, if (a j).1 = f then z j •
        ∏ i : Fin (n+1), (((a j).2 i : Multiset (Fin (N+2))).map (fun a' => V ⟨i,idx a'⟩)).prod
      else 0 := by
  classical
  rw [literalAuxiliaryNumerator, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (a j).1 = f
  · rw [if_pos hj, if_pos hj]
    have he := aeval_nativeSymmetricMonomialExponent (k := k)
      (fun i j => V ⟨i,j⟩) (fun i => Sym.map idx ((a j).2 i))
    rw [aeval_monomial,map_one,one_mul] at he
    rw [aeval_monomial, Algebra.smul_def, show (nativeNumeratorExponent d idx (a j).2).prod
      (fun q e => V q ^ e) = _ from he]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change ((((a j).2 i : Multiset (Fin (N+2))).map idx).map (fun q => V ⟨i,q⟩)).prod = _
    rw [Multiset.map_map]
    rfl
  · rw [if_neg hj, if_neg hj, map_zero]

end GonalityDensity

#print axioms GonalityDensity.coeff_literalAuxiliaryNumerator_atColumn
#print axioms GonalityDensity.literalAuxiliaryNumerator_isWeightedHomogeneous
#print axioms GonalityDensity.logHeightAff_literalAuxiliaryNumerator_coefficients_le

#print axioms GonalityDensity.aeval_literalAuxiliaryNumerator
