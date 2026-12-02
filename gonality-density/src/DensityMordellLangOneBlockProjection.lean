import DensityMordellLangProjectionWeightGap
import DensityMordellLangProjectedResidueEquation
import DensityMordellLangPrimitiveSupportDescent

/-! # A bounded equation in a single factor of the affine product -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] {r : ℕ}

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)

/-- The retained degree of a residue projection equation is the residue
field degree. In particular that coordinate actually occurs. -/
theorem degreeOf_retained_eq_residue_degree {E : Type*} [Field E] [Algebra K₀ E]
    [Module.Finite K₀ E] (x : E) (F : MvPolynomial (Fin (r+1)) k)
    (hχ : Associated (normVariableMap (K := K₀) F) (Algebra.lmul K₀ E x).charpoly) :
    F.degreeOf 0 = Module.finrank K₀ E := by
  have he := Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hχ)
  rw [LinearMap.charpoly_natDegree] at he
  change ((finSuccEquiv k r F).map (algebraMap (MvPolynomial (Fin r) k) K₀)).natDegree = _ at he
  rwa [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ K₀),
    MvPolynomial.natDegree_finSuccEquiv] at he

/-- An annihilating prefix equation excludes later blocks and the local
multiplicity excludes earlier, smaller-degree blocks. The same primitive
residue equation, with its degree and height estimates, descends to the
single block containing the retained coordinate. -/
theorem primitive_equation_in_retained_block {E : Type*} [Field E] [Algebra K₀ E]
    [Module.Finite K₀ E] {b : ℕ} (paramBlock : Fin r → Fin b) (retBlock : Fin b)
    (v : σ) (w : σ → ℕ) (δ : Fin r → ℕ) (L M e : ℕ) (h μ : ℝ)
    (hw : ∀ i, 0 < w i) (hmul : μ * (∏ i, (w i : ℝ)) ≤ e)
    (hgap : ∀ j, paramBlock j < retBlock →
      (((2*Fintype.card σ^2 : ℕ) : ℝ)^(Fintype.card σ-1)) * δ j < μ*w v)
    (x : E) (F G : MvPolynomial (Fin (r+1)) k)
    (hF : BalancedPrimitiveProjectionBounds v w δ L M h e F)
    (hprim : (finSuccEquiv k r F).IsPrimitive)
    (hχ : Associated (normVariableMap (K := K₀) F) (Algebra.lmul K₀ E x).charpoly)
    (hG₀ : G ≠ 0) (hG : Polynomial.aeval x (normVariableMap (K := K₀) G) = 0)
    (hvars : (G.vars : Set (Fin (r+1))) ⊆ insert 0 (Fin.succ '' {j | paramBlock j ≤ retBlock})) :
    let S : Set (Fin (r+1)) := insert 0 (Fin.succ '' {j | paramBlock j = retBlock})
    (F.vars : Set (Fin (r+1))) ⊆ S ∧ 0 < F.degreeOf 0 ∧
      ∃ Q : MvPolynomial S k, Q ≠ 0 ∧ MvPolynomial.rename Subtype.val Q = F := by
  classical
  intro S
  have hsub := primitive_residue_vars_subset_of_annihilating x F G hprim hχ hG₀ hG
  have hs : (F.vars : Set (Fin (r+1))) ⊆ S := by
    intro i
    refine Fin.cases (fun _ ↦ Set.mem_insert _ _) (fun j hj ↦ ?_) i
    have hg := hvars (hsub hj)
    rcases hg with he | ⟨j',hb,he⟩
    · exact (Fin.succ_ne_zero _ he).elim
    · have hje := Fin.succ_injective _ he
      subst j'
      have hble : paramBlock j ≤ retBlock := hb
      have heq : paramBlock j = retBlock := by
        by_contra hn
        exact (mem_vars_iff_degreeOf_ne_zero.mp hj) (projection_degree_zero_of_weight_gap
          v w δ L M e h μ F hw hmul hF j (hgap j (lt_of_le_of_ne hble hn)))
      exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem Fin.succ heq)
  have hy : 0 < F.degreeOf 0 := by
    rw [degreeOf_retained_eq_residue_degree x F hχ]
    exact Module.finrank_pos
  obtain ⟨Q,hQ⟩ := exists_rename_eq_of_vars_subset_range F (Subtype.val : S → Fin (r+1))
    Subtype.val_injective (by simpa using hs)
  refine ⟨hs,hy,Q,?_,hQ⟩
  rintro rfl
  rw [map_zero] at hQ
  simp [← hQ] at hy

end GonalityDensity

#print axioms GonalityDensity.primitive_equation_in_retained_block
