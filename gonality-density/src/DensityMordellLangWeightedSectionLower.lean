import DensityMordellLangWeightedSectionPolynomials
import DensityMordellLangWeightedRayLower
import DensityMordellLangWeightedLoss
import DensityMordellLangSectionComparison

/-!
# Weighted section lower bound from two leading coefficients

The same actual Cartier cut is used for every twist. An arbitrarily
small integer-ray perturbation, the two leading coefficients, and
Serre vanishing give the lower bound for the negatively twisted line.
-/

open CategoryTheory AlgebraicGeometry MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

set_option backward.isDefEq.respectTransparency false in
/-- Lower bound for global sections of the weighted negative twist on
an actual projective scheme. The quantitative inputs are the two
ordinary leading coefficients of its Euler polynomial and a common
ratio bound. The projective power inputs specify actual embeddings. -/
theorem exists_weighted_section_lower_bound
    {N : ℕ} (e : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k)))
    [IsClosedImmersion e] [e.IsOver (Spec (.of k))] {A L : LineBundleClass X}
    (M G : InvertibleSheaf X) (hM : M.IsGloballyGenerated) (hG : G.IsGloballyGenerated)
    (hm : LineBundleClass.mk M = L) (hg : LineBundleClass.mk G = L ^ 2 / A)
    (hProjectiveL : HasProjectivePower (k := k) L)
    (hProjectiveRay : ∀ s : ℕ, 0 < s → HasProjectivePower (k := k) (A ^ s * L))
    (Q : MvPolynomial (Fin 2) ℚ) (hQ : IsPairEulerPolynomial (k := k) A L N Q)
    (u : ℕ) (hDim : Q.totalDegree ≤ u + 1) (ε a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hε : ε ≤ 1) (hVol : b * ε * 2 ^ u ≤ a / 2)
    (hMain : a < (polynomialRay ![(1 : ℝ), 0] (realEulerPolynomial Q)).coeff (u + 1))
    (hLoss : (u + 1 : ℝ) * (polynomialRay ![(0 : ℝ), 1]
      (realEulerPolynomial Q)).coeff (u + 1) ≤ b) :
    ∃ s : ℕ, 0 < s ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ c : ℕ, (c : ℝ) ≤ ε * ((s * n : ℕ) : ℝ) →
      a / 4 * ((s * n : ℕ) : ℝ) ^ (u + 1) ≤
        (lineBundleSectionFinrank k (A ^ (s * n) / L ^ c) : ℝ) := by
  have hProj : X.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k e
  obtain ⟨I, hI, hClass, hCompare⟩ :=
    lineBundleSectionFinrank_le_add_sum_pure_on_cartier (k := k) A L M G hM hG hm hg
  let U (d b : ℕ) : ℝ := lineBundleSectionFinrank k (A ^ d * L ^ b)
  let V (d c : ℕ) : ℝ := lineBundleSectionFinrank k (A ^ d / L ^ c)
  let H (d : ℕ) : ℝ := lineBundleSectionFinrank k ((LineBundleClass.pullback I.subschemeι L) ^ d)
  have hComparison (d b c : ℕ) (hc : c ≤ 2 * d) : U d b ≤ V d c +
      ∑ j ∈ Finset.range (b + c), H (2 * d + b - j) := by
    unfold U V H
    rw [← Nat.cast_sum, ← Nat.cast_add]
    exact_mod_cast hCompare d b c hc
  have hH : ∃ P : Polynomial ℝ, P.natDegree ≤ u ∧ P.coeff u ≤ b ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, H n = P.eval (n : ℝ) := by
    obtain ⟨P, hP, hLead, n₀, hHP⟩ :=
      exists_weightedCartierSectionPolynomial e hQ u hDim hProjectiveL I hI hClass
    exact ⟨P, hP, hLead.le.trans hLoss, n₀, hHP⟩
  obtain ⟨δ, hδ, _, d₀, hV⟩ := Cartier_weighted_section_lower_bound U V H u ε a b
    hε ha hb hVol hComparison hH
  obtain ⟨s, hs, hS, n₁, hLower⟩ := exists_weightedRay_polynomial_lower_bound
    (realEulerPolynomial Q) (u + 1) ((totalDegree_realEulerPolynomial_le Q).trans hDim) a δ hδ hMain
  obtain ⟨n₂, hR⟩ := eventually_weightedSection_eq_polynomialRay e hQ s 1 (by
    simpa only [pow_one] using hProjectiveRay s hs)
  refine ⟨s, hs, max d₀ (max n₁ n₂), fun n hn c hc => ?_⟩
  have hD : d₀ ≤ s * n := ((le_max_left _ _).trans hn).trans (Nat.le_mul_of_pos_left _ hs)
  have hN₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hN₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hDir : (n : ℝ) ≤ δ * ((s * n : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg n)
  have hU : a * ((s * n : ℕ) : ℝ) ^ (u + 1) ≤ U (s * n) n := by
    have h := hR n hN₂
    simp only [one_mul, Nat.cast_one] at h
    exact (hLower n hN₁).trans_eq h.symm
  exact hV (s * n) hD n c hDir hc hU

end
end GonalityDensity

#print axioms GonalityDensity.exists_weighted_section_lower_bound
