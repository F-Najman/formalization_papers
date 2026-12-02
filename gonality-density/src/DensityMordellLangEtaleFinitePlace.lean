import DensityMordellLangEtaleFormalExpansion
import DensityMordellLangImplicitLocalGrowth

/-!
# Finite-place Taylor estimate on an actual étale chart

Lift the residue point to formal coordinates and apply the
nonarchimedean bound to the polynomial relation after specialization.
-/

open MvPolynomial Finsupp

namespace GonalityDensity

noncomputable section

variable {k σ A F : Type*} [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
variable [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
variable [Algebra.FormallyEtale (MvPolynomial σ k) A] [Finite σ]

omit [Finite σ] [IsScalarTower k (MvPolynomial σ k) A] [Algebra.FormallyEtale (MvPolynomial σ k) A] in
/-- Rémond's finite-place bound for the actual formal expansion of an
implicit coordinate at an étale residue point. -/
theorem abv_etaleFormalExpansion_coefficient_le_nonarchimedean_of_radius
    (φ : A →ₐ[k] F) (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (τ : A →ₐ[k] MvPowerSeries σ F)
    (hτ₀ : ∀ a, MvPowerSeries.constantCoeff (τ a) = φ a)
    (hτX : ∀ i : σ, τ (etaleCoordinate (k := k) i) =
      MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i)
    (M : ℝ) (hM : 1 ≤ M)
    (y : A) (P : MvPolynomial (Option σ) k)
    (hx : ∀ i : σ, v (φ (etaleCoordinate (k := k) i)) ≤ M) (hy : v (φ y) ≤ M)
    (hr : φ (aeval (fun j => j.elim y (etaleCoordinate (k := k))) (pderiv none P)) ≠ 0)
    (hP : aeval (fun j => j.elim y (etaleCoordinate (k := k))) P = 0)
    (B : ℝ) (hB : ∀ m, v (algebraMap k F (P.coeff m)) ≤ B) :
    ∀ d : σ →₀ ℕ, d ≠ 0 →
      v (MvPowerSeries.coeff d (τ y)) ≤
        (B * M ^ P.totalDegree /
          v (φ (aeval (fun j => j.elim y (etaleCoordinate (k := k))) (pderiv none P)))) ^
          (2 * d.degree - 1) := by
  classical
  let x₀ (j : Option σ) : A := j.elim y (etaleCoordinate (k := k))
  let x (j : Option σ) : F := φ (x₀ j)
  let Q := MvPolynomial.map (algebraMap k F) P
  let f := τ y - MvPowerSeries.C (φ y)
  have hf : MvPowerSeries.coeff 0 f = 0 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, show f = _ from rfl, map_sub,
      hτ₀, MvPowerSeries.constantCoeff_C, sub_self]
  have hCoeff (m : Option σ →₀ ℕ) : v (Q.coeff m) ≤ B := by
    change v ((MvPolynomial.map (algebraMap k F) P).coeff m) ≤ B
    rw [MvPolynomial.coeff_map]
    exact hB m
  have hEval (U : MvPolynomial (Option σ) k) :
      eval x (MvPolynomial.map (algebraMap k F) U) = φ (aeval x₀ U) := by
    rw [MvPolynomial.eval_map]
    change _ = φ.toRingHom (aeval x₀ U)
    rw [MvPolynomial.map_aeval, ← φ.comp_algebraMap]
    rfl
  have hR : eval x (pderiv none Q) = φ (aeval x₀ (pderiv none P)) := by
    rw [show pderiv none Q = MvPolynomial.map (algebraMap k F) (pderiv none P) from pderiv_map]
    exact hEval _
  have hParam (j : Option σ) : τ (x₀ j) = MvPowerSeries.C (x j) + j.elim f MvPowerSeries.X := by
    cases j with
    | none => change τ y = MvPowerSeries.C (φ y) + (τ y - MvPowerSeries.C (φ y)); abel
    | some i => exact hτX i
  have hEq : aeval (fun j : Option σ => MvPowerSeries.C (x j) + j.elim f MvPowerSeries.X) Q = 0 := by
    have hτ : (algebraMap F (MvPowerSeries σ F)).comp (algebraMap k F) =
        τ.toRingHom.comp (algebraMap k A) := by
      exact (IsScalarTower.algebraMap_eq k F (MvPowerSeries σ F)).symm.trans
        τ.comp_algebraMap.symm
    have hMap := MvPolynomial.map_aeval_eq_aeval_map (algebraMap k F) τ.toRingHom hτ P x₀
    change τ (aeval x₀ P) = aeval (fun j => τ (x₀ j)) Q at hMap
    rw [hP, map_zero] at hMap
    simpa only [hParam] using hMap.symm
  intro d hd
  have h := abv_coeff_implicitTaylor_of_coordinateBound_le v hv Q x M hM
    (fun j => j.casesOn hy hx) B hCoeff (by rwa [hR]) f hf hEq d hd
  have hF : MvPowerSeries.coeff d f = MvPowerSeries.coeff d (τ y) := by
    change MvPowerSeries.coeff d (τ y - MvPowerSeries.C (φ y)) = _
    rw [map_sub, MvPowerSeries.coeff_C, ite_eq_right hd, sub_zero]
  have hDegree : Q.totalDegree = P.totalDegree := by
    simp only [Q, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _
      (algebraMap k F).injective]
  rwa [hF, hR, hDegree] at h

/-- Rémond's finite-place bound for the actual formal expansion of an
implicit coordinate at an étale residue point. -/
theorem exists_etaleFormalExpansion_finitePlace_bound
    (φ : A →ₐ[k] F) (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (y : A) (P : MvPolynomial (Option σ) k)
    (hx : ∀ i : σ, v (φ (etaleCoordinate (k := k) i)) ≤ 1) (hy : v (φ y) ≤ 1)
    (hr : φ (aeval (fun j => j.elim y (etaleCoordinate (k := k))) (pderiv none P)) ≠ 0)
    (hP : aeval (fun j => j.elim y (etaleCoordinate (k := k))) P = 0)
    (B : ℝ) (hB : ∀ m, v (algebraMap k F (P.coeff m)) ≤ B) :
    ∃ τ : A →ₐ[k] MvPowerSeries σ F,
      (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
      (∀ i : σ, τ (etaleCoordinate (k := k) i) =
        MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i) ∧
      ∀ d : σ →₀ ℕ, d ≠ 0 →
        v (MvPowerSeries.coeff d (τ y)) ≤
          (B / v (φ (aeval (fun j => j.elim y (etaleCoordinate (k := k))) (pderiv none P)))) ^
            (2 * d.degree - 1) := by
  obtain ⟨τ, hτ₀, hτX⟩ := exists_etaleFormalExpansion (σ := σ) φ
  refine ⟨τ, hτ₀, hτX, ?_⟩
  simpa only [one_pow, mul_one] using
    abv_etaleFormalExpansion_coefficient_le_nonarchimedean_of_radius
      φ v hv τ hτ₀ hτX 1 le_rfl y P hx hy hr hP B hB

end
end GonalityDensity

#print axioms GonalityDensity.exists_etaleFormalExpansion_finitePlace_bound
