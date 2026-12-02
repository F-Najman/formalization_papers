import TauCeti.RingTheory.MvPolynomial.Kronecker
import Mathlib.LinearAlgebra.Lagrange

/-! # Coefficient descent detected by values over a characteristic-zero field -/

namespace GonalityDensity

open Finset

private theorem polynomial_coeff_mem_range_of_eval_mem_range
    {k R K : Type*} [Field k] [CharZero k] [CommRing R] [Field K]
    [Algebra k R] [Algebra k K] [Algebra R K] [IsScalarTower k R K]
    (P : Polynomial K)
    (h : ∀ a : k, P.eval (algebraMap k K a) ∈ Set.range (algebraMap R K)) (i : ℕ) :
    P.coeff i ∈ Set.range (algebraMap R K) := by
  classical
  let s := range (P.natDegree + 1)
  let v (j : ℕ) : k := j
  let w (j : ℕ) : K := algebraMap k K (v j)
  have hw : Set.InjOn w s := ((algebraMap k K).injective.comp Nat.cast_injective).injOn
  have hd : P.degree < #s := by
    rw [card_range]
    exact P.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice (fun j : ℕ ↦ h (v j))
  have hb (j : ℕ) : (Lagrange.basis s v j).map (algebraMap k K) =
      Lagrange.basis s w j := by
    simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, w]
  let Q : Polynomial R :=
    ∑ j ∈ s, Polynomial.C (r j) * (Lagrange.basis s v j).map (algebraMap k R)
  have hQ : Q.map (algebraMap R K) = P := by
    rw [Lagrange.eq_interpolate hw hd, Lagrange.interpolate_apply]
    simp only [Q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq k R K, hb, hr, w]
  exact ⟨Q.coeff i, by rw [← Polynomial.coeff_map, hQ]⟩

/-- The coefficient ring can be recovered from the values at points over the
constant field. The multivariate reduction uses a separating Kronecker weight
on the particular polynomial's finite support. -/
theorem mvPolynomial_mem_range_map_of_eval_mem_range
    {k R K σ : Type*} [Field k] [CharZero k] [CommRing R] [Field K]
    [Algebra k R] [Algebra k K] [Algebra R K] [IsScalarTower k R K]
    (P : MvPolynomial σ K)
    (h : ∀ a : σ → k, MvPolynomial.eval (fun j ↦ algebraMap k K (a j)) P ∈
      Set.range (algebraMap R K)) :
    P ∈ Set.range (MvPolynomial.map (algebraMap R K)) := by
  classical
  obtain ⟨e, he⟩ := Finsupp.exists_injOn_weight P.support
  let g : MvPolynomial σ K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun j ↦ (Polynomial.X : Polynomial K) ^ e j)
  let Q := g P
  have hQ (a : k) : Q.eval (algebraMap k K a) ∈ Set.range (algebraMap R K) := by
    let t := algebraMap k K a
    have hcomp : (Polynomial.evalRingHom t).comp g.toRingHom =
        MvPolynomial.eval (fun j ↦ algebraMap k K (a ^ e j)) := by
      apply MvPolynomial.ringHom_ext
      · intro b
        change (g (MvPolynomial.C b)).eval t = _
        simp [g, Polynomial.algebraMap_eq]
      · intro j
        change (g (MvPolynomial.X j)).eval t = _
        simp [g, t]
    change ((Polynomial.evalRingHom t).comp g.toRingHom) P ∈ _
    rw [hcomp]
    exact h (fun j ↦ a ^ e j)
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨μ, hμ, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
  have hcoeff : Q.coeff (Finsupp.weight e μ) = P.coeff μ :=
    MvPolynomial.coeff_aeval_X_pow_weight he (fun _ h ↦ h) hμ
  rw [← hcoeff]
  exact polynomial_coeff_mem_range_of_eval_mem_range Q hQ _

end GonalityDensity

#print axioms GonalityDensity.mvPolynomial_mem_range_map_of_eval_mem_range
