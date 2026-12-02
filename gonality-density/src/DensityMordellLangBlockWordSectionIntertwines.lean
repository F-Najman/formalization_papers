import DensityMordellLangBlockWordSectionMatrix
import DensityMordellLangExactLiftedWordTests

namespace GonalityDensity

open Matrix MvPolynomial Finset

/-- All columns of a product of common-denominator lifts represent
multiplication by the corresponding word. -/
theorem scaledWord_mul_basis {K A I σ : Type*} [Field K] [CommRing A] [Algebra K A]
    [Fintype I] [DecidableEq I] (u : I → A) (x : σ → A)
    (M : σ → Matrix I I K) (δ : K)
    (hM : ∀ l j, δ • (x l * u j) = ∑ i, M l i j • u i)
    (w : List σ) (j : I) :
    δ ^ w.length • ((w.map x).prod * u j) = ∑ i, (w.map M).prod i j • u i := by
  let L := Fintype.linearCombination K u
  have he (l : σ) (z : I → K) : L (M l *ᵥ z) = δ • (x l * L z) := by
    let m : A →ₗ[K] A := δ • (Algebra.lmul K A (x l))
    have hh : L.comp (M l).mulVecLin = m.comp L := by
      apply (Pi.basisFun K I).ext
      intro j
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Pi.basisFun_apply,
        Matrix.mulVec_single_one]
      rw [show L (Pi.single j 1) = u j by simp [L]]
      exact (hM l j).symm
    exact LinearMap.congr_fun hh z
  have he' (w : List σ) (z : I → K) :
      L ((w.map M).prod *ᵥ z) = δ ^ w.length • ((w.map x).prod * L z) := by
    induction w with
    | nil => simp
    | cons l w ih =>
      rw [List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec,he,ih,List.map_cons,List.prod_cons]
      rw [Algebra.mul_smul_comm,smul_smul,List.length_cons,pow_succ',mul_assoc]
  have h := he' w (Pi.single j 1)
  rw [Matrix.mulVec_single_one,show L (Pi.single j 1) = u j by simp [L]] at h
  exact h.symm

/-- For blockwise homogeneous words, the tensor section matrix acts on the
products of representatives as the original section times the product of
the denominator powers. No basis independence is required. -/
theorem blockWordSectionMatrix_represents_section
    {k K L τ κ J : Type*} [Field k] [NumberField k] [Field K] [Field L] [Algebra K L]
    [Fintype κ] [DecidableEq κ] [Fintype J] {I σ : κ → Type*}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (f : MvPolynomial τ k →+* K)
    (u : ∀ i, I i → L) (x : ∀ i, σ i → L)
    (M : ∀ i, σ i → Matrix (I i) (I i) (MvPolynomial τ k))
    (δ : κ → MvPolynomial τ k)
    (hM : ∀ i l j, f (δ i) • (x i l * u i j) = ∑ a, f (M i l a j) • u i a)
    (w : ∀ i, J → List (σ i)) (c : J → k) (d : κ → ℕ)
    (hw : ∀ i j, (w i j).length = d i) (b : (i : κ) → I i) :
    f (∏ i, δ i ^ d i) •
      ((∑ j, f (MvPolynomial.C (c j)) • ∏ i, ((w i j).map (x i)).prod) * ∏ i, u i (b i)) =
    ∑ a : (i : κ) → I i, f (blockWordSectionMatrix M w c a b) • ∏ i, u i (a i) := by
  classical
  let W (i : κ) (j : J) := ((w i j).map (M i)).prod
  have hW (i : κ) (j : J) :
      f (δ i)^d i • (((w i j).map (x i)).prod * u i (b i)) =
        ∑ a, f (W i j a (b i)) • u i a := by
    have hh := scaledWord_mul_basis (u i) (x i) (fun l ↦ (M i l).map f) (f (δ i))
      (hM i) (w i j) (b i)
    rw [hw] at hh
    have hm : (W i j).map f = ((w i j).map (fun l ↦ (M i l).map f)).prod := by
      change ((f.mapMatrix : Matrix (I i) (I i) (MvPolynomial τ k) →+* Matrix (I i) (I i) K) (W i j)) = _
      rw [show W i j = _ from rfl, map_list_prod,List.map_map]
      rfl
    simp_rw [← hm] at hh
    exact hh
  have hTerm (j : J) :
      f (∏ i, δ i ^ d i) • ((∏ i, ((w i j).map (x i)).prod) * ∏ i, u i (b i)) =
      ∑ a : (i : κ) → I i, f (∏ i, W i j (a i) (b i)) • ∏ i, u i (a i) := by
    have hLeft : f (∏ i, δ i ^ d i) •
        ((∏ i, ((w i j).map (x i)).prod) * ∏ i, u i (b i)) =
        ∏ i, f (δ i)^d i • (((w i j).map (x i)).prod * u i (b i)) := by
      simp only [Algebra.smul_def,map_prod,map_pow,Finset.prod_mul_distrib]
    rw [hLeft]
    simp_rw [hW]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Algebra.smul_def,map_prod,Finset.prod_mul_distrib]
  rw [Finset.sum_mul,Finset.smul_sum]
  calc
    _ = ∑ j : J, f (MvPolynomial.C (c j)) •
        (∑ a : (i : κ) → I i, f (∏ i, W i j (a i) (b i)) • ∏ i, u i (a i)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_mul_assoc,smul_comm,hTerm j]
    _ = _ := by
      simp only [blockWordSectionMatrix, Finset.smul_sum,map_sum,map_mul,Finset.sum_smul,smul_smul,W]
      rw [Finset.sum_comm]

end GonalityDensity

#print axioms GonalityDensity.blockWordSectionMatrix_represents_section
