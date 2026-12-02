import DensityMordellLangTensorSectionRows

/-! # Multidegree-sensitive equations of sections on products of finite projections -/

namespace GonalityDensity

open Matrix Finset MvPolynomial Height AdmissibleAbsValues TauCeti PiTensorProduct

universe u v

variable {k ι : Type u} [Field k] [NumberField k] [Fintype ι]
variable {σ : ι → Type v} {α K L : ι → Type*}
variable [∀ i, Fintype (α i)] [∀ i, Field (K i)] [∀ i, Field (L i)]
  [∀ i, Algebra k (K i)] [∀ i, Algebra (MvPolynomial (σ i) k) (K i)]
  [∀ i, IsFractionRing (MvPolynomial (σ i) k) (K i)]
  [∀ i, IsScalarTower k (MvPolynomial (σ i) k) (K i)]
  [∀ i, Algebra (K i) (L i)] [∀ i, Algebra k (L i)] [∀ i, IsScalarTower k (K i) (L i)]
  [∀ i, FiniteDimensional (K i) (L i)]

include σ K in
/-- On a product of finite projections, test any finite list of external
monomials of multidegree d with a number-field matrix. Its row cost is
the sum of the separate degree times the respective chart cost; it does
not charge one chart for the degrees on the other factors. -/
theorem exists_weighted_tensor_section_matrix (b : ∀ i, α i → L i) :
    ∃ B : ι → ℝ, (∀ i, 0 ≤ B i) ∧ ∀ {J : Type u} [Fintype J] (w : ∀ i, J → List (α i))
      (d : ι → ℕ), (∀ i j, (w i j).length = d i) →
      ∃ (m : Type (max u v)) (_ : Fintype m) (A : Matrix m J k),
        (∀ l, Height.logHeightAff (A.row l) ≤ ∑ i, d i * B i) ∧
        (∀ l, arakelovLogHeight (A.row l) ≤
          (Module.finrank ℚ k : ℝ)/2*Real.log (Nat.card J) + ∑ i, d i * B i) ∧
        ∀ c : J → k, A *ᵥ c = 0 ↔
          (∑ j, c j • tprod k (fun i ↦ ((w i j).map (b i)).prod)) = 0 := by
  classical
  choose B hB H using fun i ↦ exists_affineHeight_matrix_of_homogeneous_relations
    (k := k) (σ := σ i) (K := K i) (b i)
  refine ⟨B,hB,?_⟩
  intro J _ w d hd
  choose n hn A hA he using fun i ↦ H i (w i) (d i) (hd i)
  let (i : ι) : Fintype (n i) := hn i
  let v (i : ι) (j : J) := ((w i j).map (b i)).prod
  have he' (i : ι) (c : J → k) : A i *ᵥ c = 0 ↔ ∑ j, c j • v i j = 0 := by
    have hs (t) : algebraMap (MvPolynomial (σ i) k) (K i) (C (c t)) • v i t = c t • v i t := by
      change (algebraMap (MvPolynomial (σ i) k) (K i) (algebraMap k _ (c t))) • v i t = c t • v i t
      rw [← IsScalarTower.algebraMap_apply,algebraMap_smul]
    exact (he i c).trans (by change ((∑ t, _ • v i t) = 0) ↔ _; simp only [hs])
  let M (p : ∀ i, n i) (j : J) := ∏ i, A i (p i) j
  have Haff (p) : Height.logHeightAff (M p) ≤ ∑ i, d i * B i :=
    (logHeightAff_diagonalProduct_le (fun i ↦ (A i).row (p i))).trans
      (sum_le_sum (fun i _ ↦ hA i (p i)))
  refine ⟨(∀ i, n i),inferInstance,M,Haff,fun l ↦
    (arakelovLogHeight_le_mul_log_natCard_add_logHeight _).trans
      (add_le_add_right ((Height.logHeight_le_logHeightAff _).trans (Haff l)) _),?_⟩
  intro c
  rw [tensor_section_relation_iff_product_rows v A he' c]
  constructor
  · intro h p
    simpa [Matrix.mulVec,dotProduct,M,mul_comm] using congrFun h p
  · intro h
    funext p
    simpa [Matrix.mulVec,dotProduct,M,mul_comm] using h p

end GonalityDensity

#print axioms GonalityDensity.exists_weighted_tensor_section_matrix
