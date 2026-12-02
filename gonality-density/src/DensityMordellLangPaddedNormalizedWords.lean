import DensityMordellLangOriginalChartNumerator
import Mathlib.Data.Finsupp.Multiset

namespace GonalityDensity

open MvPolynomial Finset Height

/-- Write a block-capped polynomial as the original sparse coefficient tuple
and actual words of exact block length, padding with the coordinate equal
to one. The padding does not change any coefficient height. -/
theorem exists_padded_normalized_words
    {k A κ : Type*} [Field k] [NumberField k] [CommRing A] [Algebra k A]
    [Fintype κ] {η : κ → Type*} [∀ i, Fintype (η i)]
    (x : ∀ i, Option (η i) → A) (hx : ∀ i, x i none = 1)
    (P : MvPolynomial (Σ i, η i) k) (w : κ → ℕ)
    (hP : ∀ t ∈ P.support, ∀ i, monomialBlockDegree Sigma.fst t i ≤ w i)
    (q : ℕ) (hq : ∀ i, Fintype.card (η i) ≤ q) :
    ∃ word : ∀ i, P.support → List (Option (η i)),
      (∀ i t, (word i t).length = w i) ∧
      Fintype.card P.support ≤ (2^q)^(∑ i, w i) ∧
      MvPolynomial.aeval (fun t : Σ i, η i ↦ x t.1 (some t.2)) P =
        ∑ t : P.support, (P.coeff t.val) • ∏ i, ((word i t).map (x i)).prod := by
  classical
  let e (t : (Σ i, η i) →₀ ℕ) (i : κ) := Finsupp.sigmaFinsuppEquivPiFinsupp t i
  have he (t : (Σ i, η i) →₀ ℕ) (i : κ) (j : η i) : e t i j = t ⟨i,j⟩ :=
    Finsupp.sigmaFinsuppEquivPiFinsupp_apply t i j
  have hBlock (t : (Σ i, η i) →₀ ℕ) (i : κ) : (e t i).degree = monomialBlockDegree Sigma.fst t i := by
    rw [Finsupp.degree_eq_sum]
    unfold monomialBlockDegree
    rw [Finset.sum_filter]
    change _ = t.sum (fun j n ↦ if j.1 = i then n else 0)
    rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_sigma,Finset.sum_eq_single i]
    · simp [he]
    · intro j _ hj
      simp [hj]
    · simp
  let L (i : κ) (t : P.support) := ((e t.val i).toMultiset.toList).map some
  have hL (i : κ) (t : P.support) : (L i t).length = monomialBlockDegree Sigma.fst t.val i := by
    rw [show (L i t).length = _ from List.length_map _]
    rw [Multiset.length_toList,Finsupp.card_toMultiset]
    exact hBlock t.val i
  let W (i : κ) (t : P.support) := L i t ++ List.replicate (w i - (L i t).length) none
  refine ⟨W,fun i t ↦ ?_,?_,?_⟩
  · rw [show W i t = _ from rfl, List.length_append,List.length_replicate,
      Nat.add_sub_of_le (by rw [hL]; exact hP t.val t.property i)]
  · have hdeg (j : Σ i, η i) : P.degreeOf j ≤ w j.1 := by
      apply degreeOf_le_iff.mpr
      intro t ht
      refine le_trans ?_ (hP t ht j.1)
      by_cases hj : j ∈ t.support
      · exact single_le_sum (f := t) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨hj,rfl⟩)
      · simp [Finsupp.notMem_support_iff.mp hj]
    rw [Fintype.card_coe]
    refine (card_support_le_two_pow P).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ ∑ j : Σ i, η i, w j.1 := Finset.sum_le_sum (fun j _ ↦ hdeg j)
      _ = ∑ i, Fintype.card (η i) * w i := by rw [Fintype.sum_sigma]; simp
      _ ≤ ∑ i, q * w i := Finset.sum_le_sum (fun i _ ↦ Nat.mul_le_mul_right _ (hq i))
      _ = _ := (Finset.mul_sum _ _ _).symm
  · have hmon (i : κ) (t : P.support) : ((W i t).map (x i)).prod =
        ∏ j : η i, x i (some j) ^ e t.val i j := by
      simp only [W,L,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,hx,one_pow,mul_one,
        List.map_map]
      let f (a : η i) := x i (some a)
      change (((e t.val i).toMultiset.toList).map f).prod = _
      have h := Finsupp.prod_toMultiset (Finsupp.mapDomain f (e t.val i))
      rw [← Finsupp.toMultiset_map,
        Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_fintype _ _ (fun j ↦ pow_zero (f j))] at h
      rw [← h]
      change (↑(((e t.val i).toMultiset.toList).map f) : Multiset A).prod = _
      rw [← Multiset.map_coe,Multiset.coe_toList]
    have hs : P = ∑ t : P.support, monomial t.val (P.coeff t.val) := by
      rw [show (univ : Finset P.support) = P.support.attach by ext; simp]
      exact P.as_sum.trans (Finset.sum_attach P.support (fun t ↦ monomial t (P.coeff t))).symm
    conv_lhs => rw [hs]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [MvPolynomial.aeval_monomial,Algebra.smul_def]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),Fintype.prod_sigma]
    exact Finset.prod_congr rfl (fun i _ ↦ by simpa only [he] using (hmon i t).symm)

end GonalityDensity

#print axioms GonalityDensity.exists_padded_normalized_words
