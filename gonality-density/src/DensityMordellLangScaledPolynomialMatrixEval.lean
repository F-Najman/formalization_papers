import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace GonalityDensity

/-- Polynomial evaluation on a scaled multiplication matrix, with one
common denominator cleared at a prescribed degree cap. -/
noncomputable def scaledPolynomialMatrixEval {R I : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] (δ : R) (T : Matrix I I R)
    (Q : Polynomial R) (d : ℕ) : Matrix I I R :=
  ∑ l ∈ Finset.range (d+1), (Q.coeff l * δ^(d-l)) • T^l

theorem scaledPolynomialMatrixEval_map {R K A I : Type*} [CommRing R]
    [Field K] [CommRing A] [Algebra K A] [Fintype I] [DecidableEq I]
    (f : R →+* K) (ρ : A →ₐ[K] Matrix I I K)
    (δ : R) (T : Matrix I I R) (t : A) (hT : f.mapMatrix T = ρ (f δ • t))
    (Q : Polynomial R) (d : ℕ) (hQ : Q.natDegree ≤ d) :
    f.mapMatrix (scaledPolynomialMatrixEval δ T Q d) =
      ρ (f δ ^ d • Polynomial.aeval t (Q.map f)) := by
  classical
  have he (a : R) (M : Matrix I I R) : f.mapMatrix (a • M) = f a • f.mapMatrix M := by
    ext i j : 1
    exact map_mul f a (M i j)
  rw [scaledPolynomialMatrixEval, map_sum]
  have h_eval : Polynomial.aeval t (Q.map f) =
      ∑ l ∈ Finset.range (d+1), f (Q.coeff l) • t^l := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap K A)
      (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hQ)) t]
    simp only [Polynomial.coeff_map, Algebra.smul_def]
  rw [h_eval, Finset.smul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hld : l ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hp : f.mapMatrix (T^l) = (f.mapMatrix T)^l := (f.mapMatrix : Matrix I I R →+* Matrix I I K).map_pow T l
  rw [he,map_mul f,map_pow f,hp,hT,← map_pow ρ,← map_smul ρ]
  apply congrArg ρ
  rw [smul_pow, smul_smul, smul_smul, mul_assoc, ← pow_add,
    Nat.sub_add_cancel hld, mul_comm (f (Q.coeff l))]

/-- Compatibility of the scaled polynomial matrix evaluation with changes
of the coefficient ring. -/
theorem scaledPolynomialMatrixEval_baseChange {R S I : Type*} [CommRing R] [CommRing S]
    [Fintype I] [DecidableEq I] (f : R →+* S) (δ : R) (T : Matrix I I R)
    (Q : Polynomial R) (d : ℕ) :
    f.mapMatrix (scaledPolynomialMatrixEval δ T Q d) =
      scaledPolynomialMatrixEval (f δ) (f.mapMatrix T) (Q.map f) d := by
  classical
  unfold scaledPolynomialMatrixEval
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have he (a : R) (M : Matrix I I R) : f.mapMatrix (a • M) = f a • f.mapMatrix M := by
    ext i j : 1
    exact map_mul f a (M i j)
  rw [he, map_mul f, map_pow f, Polynomial.coeff_map]
  rw [show f.mapMatrix (T^l) = (f.mapMatrix T)^l from
    (f.mapMatrix : Matrix I I R →+* Matrix I I S).map_pow T l]

/-- A word of common-denominator multiplication matrices represents
multiplication by the corresponding word with the expected scalar. -/
theorem scaledMultiplicationWord_map {R K A I σ : Type*} [CommRing R]
    [Field K] [CommRing A] [Algebra K A] [Fintype I] [DecidableEq I]
    (f : R →+* K) (ρ : A →ₐ[K] Matrix I I K)
    (δ : R) (M : σ → Matrix I I R) (x : σ → A)
    (hM : ∀ l, f.mapMatrix (M l) = ρ (f δ • x l)) (w : List σ) :
    f.mapMatrix (w.map M).prod = ρ (f δ ^ w.length • (w.map x).prod) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons,List.prod_cons,map_mul,ih,hM,← map_mul ρ,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      List.length_cons,List.map_cons,List.prod_cons,pow_succ']

end GonalityDensity

#print axioms GonalityDensity.scaledPolynomialMatrixEval_map
