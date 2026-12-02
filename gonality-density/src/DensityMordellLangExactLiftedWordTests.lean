import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Exact tests with multiplication lifts and the finite relation span -/

namespace GonalityDensity

open Matrix Finset
open scoped Matrix

variable {K A B σ : Type*} [Field K] [CommRing A] [Algebra K A]
  [Fintype B] [DecidableEq B]

/-- Multiplication lifts on a spanning family compute the ordinary
word evaluation modulo the relation space. No basis hypothesis on the
chosen spanning family is needed. -/
theorem liftedWord_evaluation
    (u : B → A) (b : σ → A) (T : σ → Matrix B B K) (δ : K)
    (hT : ∀ i j, δ • (b i * u j) = ∑ l : B, T i l j • u l)
    (v : B → K) (hv : (∑ j : B, v j • u j) = 1) (w : List σ) :
    (∑ j : B, ((w.map T).prod *ᵥ v) j • u j) = δ^w.length • (w.map b).prod := by
  let L := Fintype.linearCombination K u
  have he (i : σ) (x : B → K) : L (T i *ᵥ x) = δ • (b i * L x) := by
    let m : A →ₗ[K] A := δ • (Algebra.lmul K A (b i))
    have hh : L.comp (T i).mulVecLin = m.comp L := by
      apply (Pi.basisFun K B).ext
      intro j
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Pi.basisFun_apply,
        Matrix.mulVec_single_one, Matrix.col_apply]
      rw [show L (Pi.single j 1) = u j by
        simpa [L] using (Fintype.linearCombination_apply_single K u j (1 : K))]
      exact (hT i j).symm
    exact LinearMap.congr_fun hh x
  change L ((w.map T).prod *ᵥ v) = _
  induction w with
  | nil => simpa [L,Fintype.linearCombination_apply] using hv
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec,he,ih,List.map_cons,List.prod_cons]
    rw [Algebra.mul_smul_comm,smul_smul,List.length_cons,pow_succ']

/-- The arithmetic word tests are exact after testing the lifted vector
against the relation space of the quotient. A common degree makes the
common nonzero denominator cancel. -/
theorem homogeneous_relation_iff_liftedWord_mem_relationSpan
    {J R : Type*} [Fintype J] [Finite R]
    (u : B → A) (b : σ → A) (T : σ → Matrix B B K) (δ : K) (hδ : δ ≠ 0)
    (hT : ∀ i j, δ • (b i * u j) = ∑ l : B, T i l j • u l)
    (v : B → K) (hv : (∑ j : B, v j • u j) = 1)
    (Z : R → B → K)
    (hZ : ∀ y : B → K, (∑ j : B, y j • u j) = 0 ↔
      y ∈ Submodule.span K (Set.range Z))
    (w : J → List σ) (d : ℕ) (hd : ∀ l, (w l).length = d) (c : J → K) :
    (∑ l, c l • ((w l).map b).prod) = 0 ↔
      (∑ l, c l • (((w l).map T).prod *ᵥ v)) ∈ Submodule.span K (Set.range Z) := by
  classical
  rw [← hZ]
  let L := Fintype.linearCombination K u
  change _ ↔ L (∑ l, c l • (((w l).map T).prod *ᵥ v)) = 0
  have hh (l : J) : L (((w l).map T).prod *ᵥ v) = δ^d • ((w l).map b).prod := by
    rw [← hd l]
    exact liftedWord_evaluation u b T δ hT v hv (w l)
  simp only [map_sum,map_smul,hh,smul_comm (c _) (δ^d),← Finset.smul_sum]
  exact (smul_eq_zero_iff_right (pow_ne_zero _ hδ)).symm

end GonalityDensity

#print axioms GonalityDensity.liftedWord_evaluation
#print axioms GonalityDensity.homogeneous_relation_iff_liftedWord_mem_relationSpan
