import DensityMordellLangNormalFormRowHeight
import DensityMordellLangSiegelNonzeroSection
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Exact coefficient tests for homogeneous relations on a finite projection -/

namespace GonalityDensity

open Matrix Finset MvPolynomial Height AdmissibleAbsValues TauCeti
open scoped nonZeroDivisors

universe v

variable {k ι K L : Type*} {σ : Type v} [Field k] [Fintype ι]
  [Field K] [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]
  [Field L] [Algebra K L] [FiniteDimensional K L]

/-- One nonzero denominator clears multiplication by a fixed list of
functions on a finite projection. A word of length d is represented by
the product of those polynomial matrices with the denominator to power d. -/
theorem exists_polynomial_multiplication_matrices (b : ι → L) :
    let R := MvPolynomial σ k
    let N := Fin (Module.finrank K L)
    ∃ (δ : R) (M : ι → Matrix N N R) (ρ : L →ₐ[K] Matrix N N K),
      δ ≠ 0 ∧ Function.Injective ρ ∧ ∀ w : List ι,
        (algebraMap R K).mapMatrix (w.map M).prod =
          algebraMap R K δ ^ w.length • ρ (w.map b).prod := by
  classical
  intro R N
  let ρ := (LinearMap.toMatrixAlgEquiv (Module.finBasis K L)).toAlgHom.comp (Algebra.lmul K L)
  let a (u : ι × N × N) := ρ (b u.1) u.2.1 u.2.2
  obtain ⟨δ,hδ⟩ := IsLocalization.exist_integer_multiples R⁰ (univ : Finset (ι × N × N)) a
  have hh (u : ι × N × N) : ∃ t : R, algebraMap R K t = algebraMap R K δ.val * a u := by
    obtain ⟨t,ht⟩ := hδ u (mem_univ _)
    exact ⟨t, ht.trans (Algebra.smul_def _ _)⟩
  choose t ht using hh
  let M (l : ι) : Matrix N N R := fun i j ↦ t (l,i,j)
  have he (l : ι) : (algebraMap R K).mapMatrix (M l) = algebraMap R K δ.val • ρ (b l) :=
    Matrix.ext (fun i j ↦ ht (l,i,j))
  refine ⟨δ.val,M,ρ,nonZeroDivisors.ne_zero δ.property,
    (LinearMap.toMatrixAlgEquiv _).injective.comp (Algebra.lmul_injective (R := K)),?_⟩
  intro w
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, he, ih, smul_mul_assoc,
      mul_smul_comm, smul_smul, pow_succ]
    

omit [Fintype ι] [FiniteDimensional K L] in
/-- Coefficient tests on matrices over the polynomial ring detect the actual
function-field relation, even when some of the coefficients or matrix entries
vanish. A common homogeneous degree permits cancellation of one denominator. -/
theorem section_relation_iff_matrix_coefficients {n J : Type*} [Fintype n] [DecidableEq n] [Fintype J]
    (b : ι → L) (δ : MvPolynomial σ k) (hδ : δ ≠ 0)
    (M : ι → Matrix n n (MvPolynomial σ k)) (ρ : L →ₐ[K] Matrix n n K) (hρ : Function.Injective ρ)
    (hM : ∀ w : List ι, (algebraMap (MvPolynomial σ k) K).mapMatrix (w.map M).prod =
      algebraMap (MvPolynomial σ k) K δ ^ w.length • ρ (w.map b).prod)
    (w : J → List ι) (D : ℕ) (hD : ∀ j, (w j).length = D) (c : J → k) :
    (∑ j, (algebraMap (MvPolynomial σ k) K (C (c j))) • ((w j).map b).prod = 0) ↔
      ∀ i j a, ∑ l, c l * (((w l).map M).prod i j).coeff a = 0 := by
  classical
  let R := MvPolynomial σ k
  let V := ∑ l, (C (c l) : R) • ((w l).map M).prod
  let t := ∑ l, (algebraMap R K (C (c l))) • ((w l).map b).prod
  let a := algebraMap R K δ ^ D
  have ha : a ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hδ)
  have he : (algebraMap R K).mapMatrix V = a • ρ t := by
    dsimp only [V,t]
    rw [map_sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hmap : (algebraMap R K).mapMatrix ((C (c l) : R) • ((w l).map M).prod) =
        algebraMap R K (C (c l)) • (algebraMap R K).mapMatrix ((w l).map M).prod := by
      apply Matrix.ext
      intro i j
      change algebraMap R K ((C (c l)) * ((w l).map M).prod i j) = _
      exact map_mul _ _ _
    rw [hmap,hM,hD,map_smul ρ,smul_comm]
  have hequiv : t = 0 ↔ V = 0 := by
    have inj : Function.Injective ((algebraMap R K).mapMatrix : Matrix n n R →+* Matrix n n K) := by
      intro A B h
      exact Matrix.ext (fun i j ↦ IsFractionRing.injective R K (congrFun (congrFun h i) j))
    rw [← map_eq_zero_iff _ inj,he,smul_eq_zero_iff_right ha,map_eq_zero_iff _ hρ]
  have hentry (i j : n) (a : σ →₀ ℕ) : (V i j).coeff a = ∑ l, c l * (((w l).map M).prod i j).coeff a := by
    simp [V,Matrix.sum_apply, ← MvPolynomial.smul_eq_C_mul]
  change t = 0 ↔ _
  rw [hequiv]
  constructor
  · intro h i j a; rw [← hentry,h]; simp
  · intro h
    apply Matrix.ext
    intro i j
    apply MvPolynomial.ext
    intro a
    simpa [hentry] using h i j a

/-- For a fixed finite projection and fixed coordinate functions, all
homogeneous relations on any prescribed finite family of monomials of
degree D are the kernel of an actual matrix over the number field. Its
affine row heights are at most a fixed constant times D. -/
theorem exists_affineHeight_matrix_of_homogeneous_relations [NumberField k] (b : ι → L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {J : Type*} [Fintype J] (w : J → List ι) (D : ℕ),
      (∀ j, (w j).length = D) →
      ∃ (m : Type v) (_ : Fintype m) (A : Matrix m J k),
        (∀ l, Height.logHeightAff (A.row l) ≤ D*B) ∧
        ∀ c : J → k, A *ᵥ c = 0 ↔
          ∑ l, (algebraMap (MvPolynomial σ k) K (C (c l))) • ((w l).map b).prod = 0 := by
  classical
  let R := MvPolynomial σ k
  let N := Fin (Module.finrank K L)
  obtain ⟨δ,M,ρ,hδ,hρ,hM⟩ := exists_polynomial_multiplication_matrices (k := k) (σ := σ) (K := K) b
  let I := Σ l : ι, Σ i : N, Σ j : N, (M l i j).support
  let x (u : I) := (M u.1 u.2.1 u.2.2.1).coeff u.2.2.2.val
  let S := univ.sup (fun u : ι × N × N ↦ (M u.1 u.2.1 u.2.2).support.card)
  have hx (l i j a) : (M l i j).coeff a = 0 ∨ ∃ u, (M l i j).coeff a = x u := by
    by_cases hz : (M l i j).coeff a = 0
    · exact Or.inl hz
    · exact Or.inr ⟨⟨l,i,j,a,mem_support_iff.mpr hz⟩,rfl⟩
  have hs (l i j) : (M l i j).support.card ≤ S := le_sup
    (f := fun u : ι × N × N ↦ (M u.1 u.2.1 u.2.2).support.card) (mem_univ (l,i,j))
  let B : ℝ := totalWeight k * Real.log (max 1 (Fintype.card N * S : ℕ)) + Height.logHeightAff x
  refine ⟨B,add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))) (Height.logHeightAff_nonneg _),?_⟩
  intro J _ w D hD
  let T (l : J) := ((w l).map M).prod
  let support (i j : N) := univ.biUnion (fun l : J ↦ (T l i j).support)
  let m := Σ i : N, Σ j : N, support i j
  let A (u : m) (l : J) := (T l u.1 u.2.1).coeff u.2.2.val
  refine ⟨m,inferInstance,A,fun u ↦ ?_,fun c ↦ ?_⟩
  · have hh := logHeightAff_matrix_word_coefficients_le M x hx S hs w (fun _ ↦ u.1)
      (fun _ ↦ u.2.1) (fun _ ↦ u.2.2.val) D (fun l ↦ (hD l).le)
    exact hh
  · rw [section_relation_iff_matrix_coefficients b δ hδ M ρ hρ hM w D hD c]
    constructor
    · intro h i j a
      by_cases ha : a ∈ support i j
      · have hv := congrFun h (⟨i,j,a,ha⟩ : m)
        simpa [Matrix.mulVec, dotProduct, A,T,mul_comm] using hv
      · apply Finset.sum_eq_zero
        intro l _
        have hh : a ∉ (T l i j).support := fun hmem ↦ ha (mem_biUnion.mpr ⟨l,mem_univ _,hmem⟩)
        simp only [← show T l = ((w l).map M).prod from rfl, notMem_support_iff.mp hh, mul_zero]
    · intro h
      funext u
      simpa [Matrix.mulVec,dotProduct,A,T,mul_comm] using h u.1 u.2.1 u.2.2.val

/-- For a fixed finite projection and fixed coordinate functions, all
homogeneous relations on any prescribed finite family of monomials of
degree D are the kernel of an actual matrix over the number field. Its
Arakelov row heights are at most a fixed constant times D plus the
Euclidean row-normalization term. -/
theorem exists_bounded_matrix_of_homogeneous_relations [NumberField k] (b : ι → L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {J : Type*} [Fintype J] (w : J → List ι) (D : ℕ),
      (∀ j, (w j).length = D) →
      ∃ (m : Type v) (_ : Fintype m) (A : Matrix m J k),
        (∀ l, arakelovLogHeight (A.row l) ≤
          (Module.finrank ℚ k : ℝ)/2*Real.log (Nat.card J)+D*B) ∧
        ∀ c : J → k, A *ᵥ c = 0 ↔
          ∑ l, (algebraMap (MvPolynomial σ k) K (C (c l))) • ((w l).map b).prod = 0 := by
  obtain ⟨B,hB,H⟩ := exists_affineHeight_matrix_of_homogeneous_relations (k := k) (σ := σ) (K := K) b
  refine ⟨B,hB,?_⟩
  intro J _ w D hD
  obtain ⟨m,hm,A,hA,he⟩ := H w D hD
  exact ⟨m,hm,A,fun l ↦ (arakelovLogHeight_le_mul_log_natCard_add_logHeight _).trans
    (add_le_add_right ((Height.logHeight_le_logHeightAff _).trans (hA l)) _),he⟩

end GonalityDensity

#print axioms GonalityDensity.exists_polynomial_multiplication_matrices
#print axioms GonalityDensity.section_relation_iff_matrix_coefficients

#print axioms GonalityDensity.exists_bounded_matrix_of_homogeneous_relations
