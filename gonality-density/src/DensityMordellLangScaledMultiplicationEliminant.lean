import DensityMordellLangSurjectiveBorderPencil
import DensityMordellLangHypersurfaceFibre
import Mathlib.LinearAlgebra.Charpoly.Basic

namespace GonalityDensity

open Matrix MvPolynomial
open scoped Polynomial

/-- A common denominator and a multiplication lift on any spanning system
give an actual nonzero polynomial eliminant. Dependence among the
spanning system is permitted. -/
theorem scaled_multiplication_eliminant_of_spanning
    {k A I : Type*} [Field k] {n : ℕ}
    [CommRing A] [Algebra (FractionRing (MvPolynomial (Fin n) k)) A]
    [Module.Finite (FractionRing (MvPolynomial (Fin n) k)) A]
    [Fintype I] [DecidableEq I]
    (δ : MvPolynomial (Fin n) k) (hδ : δ ≠ 0)
    (M : Matrix I I (MvPolynomial (Fin n) k)) (x : A) (u : I → A)
    (hu : Submodule.span (FractionRing (MvPolynomial (Fin n) k)) (Set.range u) = ⊤)
    (hM : let K := FractionRing (MvPolynomial (Fin n) k)
      let a := algebraMap (MvPolynomial (Fin n) k) K
      ∀ j, (a δ) • (x * u j) = ∑ i, (a (M i j)) • u i) :
    let K := FractionRing (MvPolynomial (Fin n) k)
    let P := (finSuccEquiv k n).symm
      (M.charpoly.comp (Polynomial.C δ * Polynomial.X))
    P ≠ 0 ∧ Polynomial.aeval x (normVariableMap (K := K) P) = 0 := by
  intro K P
  classical
  let R := MvPolynomial (Fin n) k
  let a := algebraMap R K
  let f := Algebra.lmul K A (a δ • x)
  have hc : f.charpoly ∣ (M.map a).charpoly := by
    refine charpoly_dvd_matrix_charpoly_of_spanning f u (M.map a) hu ?_
    intro j
    rw [show f (u j) = (a δ) • (x * u j) from Algebra.smul_mul_assoc _ _ _]
    exact hM j
  have hp : normVariableMap (K := K) P =
      (M.map a).charpoly.comp (Polynomial.C (a δ) * Polynomial.X) := by
    unfold normVariableMap
    change Polynomial.map a ((finSuccEquiv k n) P) = _
    rw [show (finSuccEquiv k n) P = _ from (finSuccEquiv k n).apply_symm_apply _,
      Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Matrix.charpoly_map]
  have hδa : a δ ≠ 0 := (map_ne_zero_iff a (IsFractionRing.injective R K)).2 hδ
  constructor
  · intro hn
    rw [hn,map_zero] at hp
    have hinner : 0 < (Polynomial.C (a δ) * (Polynomial.X : K[X])).natDegree := by
      simp [Polynomial.natDegree_C_mul, hδa]
    exact (Polynomial.comp_eq_zero_iff.mp hp.symm).elim (Matrix.charpoly_monic _).ne_zero
      (fun h ↦ by rw [h.2, Polynomial.natDegree_C] at hinner; omega)
  · rw [hp, Polynomial.aeval_comp]
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def]
    obtain ⟨Q,hQ⟩ := hc
    rw [hQ,map_mul,Algebra.aeval_self_charpoly_lmul,zero_mul]

end GonalityDensity

#print axioms GonalityDensity.scaled_multiplication_eliminant_of_spanning
