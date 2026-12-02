import DensityMordellLangCartierHilbert
import DensityMordellLangHilbertRays
import DensityMordellLangProjectiveHilbertPowers
import DensityMordellLangPolynomialGrowth

/-!
# Actual weighted section polynomials

One Euler polynomial computes the twists in both line classes. Its
rays give the section polynomial along any projective power, and its
first difference computes the sections on the fixed Cartier cut.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {N : ℕ}

local notation "P" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k))

/-- A bivariate polynomial computes all Euler twists in these two line-bundle classes. -/
def IsPairEulerPolynomial (A L : LineBundleClass X) (N : ℕ) (Q : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ m : Fin 2 → ℤ, MvPolynomial.eval (fun i => (m i : ℚ)) Q =
    (LineBundleClass.eulerCharBelow k (A ^ m 0 * L ^ m 1) (N + 1) : ℚ)

theorem exists_isPairEulerPolynomial [Infinite k]
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver (Spec (.of k))]
    (d : ℕ) (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (F G : InvertibleSheaf X) (hF : F.IsGloballyGenerated) (hG : G.IsGloballyGenerated) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ d ∧
      IsPairEulerPolynomial (k := k) (LineBundleClass.mk F) (LineBundleClass.mk G) N Q := by
  let L : Fin 2 → InvertibleSheaf X := ![F, G]
  have hL (i : Fin 2) : (L i).IsGloballyGenerated := by
    fin_cases i
    · exact hF
    · exact hG
  obtain ⟨Q, hQ, hQ'⟩ := exists_eulerPolynomial_globallyGenerated d e hd L hL
  refine ⟨Q, hQ, fun m => ?_⟩
  simpa only [eulerTwists, Fin.prod_univ_two, L, Matrix.cons_val_zero, Matrix.cons_val_one] using hQ' m

/-- Extend the rational Euler polynomial to the real coefficients used
in the quantitative estimates. -/
def realEulerPolynomial (Q : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.map (algebraMap ℚ ℝ) Q

theorem totalDegree_realEulerPolynomial_le (Q : MvPolynomial (Fin 2) ℚ) :
    (realEulerPolynomial Q).totalDegree ≤ Q.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset (algebraMap ℚ ℝ) Q)

private theorem eval_realEulerPolynomial_int (Q : MvPolynomial (Fin 2) ℚ)
    (w : Fin 2 → ℤ) : MvPolynomial.eval (fun i => (w i : ℝ)) (realEulerPolynomial Q) =
      (algebraMap ℚ ℝ) (MvPolynomial.eval (fun i => (w i : ℚ)) Q) := by
  rw [realEulerPolynomial, MvPolynomial.eval_map]
  change _ = (algebraMap ℚ ℝ) (eval₂Hom (RingHom.id ℚ) (fun i => (w i : ℚ)) Q)
  rw [map_eval₂Hom, RingHom.comp_id]
  simp only [coe_eval₂Hom, map_intCast]

private theorem eval_polynomialRay_weightedEuler {A L : LineBundleClass X}
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : IsPairEulerPolynomial (k := k) A L N Q)
    (s t n : ℤ) :
    (polynomialRay ![(s : ℝ), (t : ℝ)] (realEulerPolynomial Q)).eval (n : ℝ) =
      (LineBundleClass.eulerCharBelow k (A ^ (s * n) * L ^ (t * n)) (N + 1) : ℝ) := by
  rw [eval_polynomialRay]
  let w : Fin 2 → ℤ := ![s * n, t * n]
  have hDir : (fun i => ![(s : ℝ), (t : ℝ)] i * (n : ℝ)) = fun i => (w i : ℝ) := by
    funext i
    fin_cases i <;> simp [w]
  rw [hDir, eval_realEulerPolynomial_int, hQ w, map_intCast]
  rfl

/-- Section counts along an actual projective ray satisfy the
corresponding specialization of the two-variable Euler polynomial. -/
theorem eventually_weightedSection_eq_polynomialRay
    (e : X ⟶ P) [IsClosedImmersion e] {A L : LineBundleClass X}
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : IsPairEulerPolynomial (k := k) A L N Q)
    (s t : ℕ) (hRay : HasProjectivePower (k := k) (A ^ s * L ^ t)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (lineBundleSectionFinrank k (A ^ (s * n) * L ^ (t * n)) : ℝ) =
      (polynomialRay ![(s : ℝ), (t : ℝ)] (realEulerPolynomial Q)).eval (n : ℝ) := by
  obtain ⟨n₀, hN⟩ := exists_lineBundleSectionFinrank_eq_eulerCharBelow_of_projectivePower hRay N e
  refine ⟨n₀, fun n hn => ?_⟩
  have hCast := eval_polynomialRay_weightedEuler hQ (s : ℤ) (t : ℤ) (n : ℤ)
  simp only [Int.cast_natCast, ← Int.natCast_mul, zpow_natCast] at hCast
  rw [hCast]
  have h := hN n hn
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  exact_mod_cast h

set_option backward.isDefEq.respectTransparency false in
/-- For the fixed actual Cartier cut, the leading section coefficient
is determined by the same ambient Euler polynomial in the pure ray. -/
theorem exists_weightedCartierSectionPolynomial
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver (Spec (.of k))]
    {A L : LineBundleClass X} {Q : MvPolynomial (Fin 2) ℚ}
    (hQ : IsPairEulerPolynomial (k := k) A L N Q) (d : ℕ) (hD : Q.totalDegree ≤ d + 1)
    (hL : HasProjectivePower (k := k) L) (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hClass : LineBundleClass.mk hI.toInvertibleSheaf = L⁻¹) :
    let P₀ := polynomialRay ![(0 : ℝ), 1] (realEulerPolynomial Q)
    ∃ H : Polynomial ℝ, H.natDegree ≤ d ∧ H.coeff d = (d + 1 : ℝ) * P₀.coeff (d + 1) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, (lineBundleSectionFinrank k
        ((LineBundleClass.pullback I.subschemeι L) ^ n) : ℝ) = H.eval (n : ℝ) := by
  let P₀ := polynomialRay ![(0 : ℝ), 1] (realEulerPolynomial Q)
  let e' := I.subschemeι ≫ e
  have hE' : IsClosedImmersion e' := inferInstanceAs (IsClosedImmersion (I.subschemeι ≫ e))
  have hP : P₀.natDegree ≤ d + 1 := (natDegree_polynomialRay_le _ _).trans
    ((totalDegree_realEulerPolynomial_le Q).trans hD)
  have hEval (m : ℤ) : P₀.eval (m : ℝ) = (LineBundleClass.eulerCharBelow k (L ^ m) (N + 1) : ℝ) := by
    simpa only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zpow_zero] using
      eval_polynomialRay_weightedEuler hQ 0 1 m
  obtain ⟨n₀, hn₀⟩ := exists_lineBundleSectionFinrank_eq_eulerCharBelow_of_projectivePower
    (hL.pullback_of_closedImmersion I.subschemeι) N e'
  let H := P₀ - P₀.taylor (-1)
  refine ⟨H, natDegree_backwardDifference_le _ _ hP, coeff_backwardDifference _ _ hP, n₀,
    fun n hn => ?_⟩
  have h := lineBundleEulerDifference_of_cartier e I hI (L ^ (n : ℤ))
  rw [hClass, ← zpow_sub_one, LineBundleClass.pullback_zpow] at h
  simp only [zpow_natCast] at h
  change _ = (P₀ - P₀.taylor (-1)).eval (n : ℝ)
  rw [Polynomial.eval_sub, Polynomial.taylor_eval, ← sub_eq_add_neg]
  change _ = P₀.eval ((n : ℤ) : ℝ) - P₀.eval (((n : ℤ) : ℝ) - 1)
  rw [← Int.cast_one, ← Int.cast_sub, hEval, hEval, ← Int.cast_sub]
  simp only [zpow_natCast]
  rw [h]
  exact_mod_cast hn₀ n hn

end
end GonalityDensity

#print axioms GonalityDensity.exists_isPairEulerPolynomial
#print axioms GonalityDensity.eventually_weightedSection_eq_polynomialRay
#print axioms GonalityDensity.exists_weightedCartierSectionPolynomial
