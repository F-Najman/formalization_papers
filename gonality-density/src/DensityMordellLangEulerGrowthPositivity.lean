import DensityMordellLangWeightedSectionPolynomials
import DensityMordellLangSectionComparison
import DensityMordellLangLeadingOrder
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positivity of the Euler coefficient from section growth

Compare a globally generated line with arbitrarily small positive
projective perturbations. A uniform degree-`d` lower bound for its
section spaces then gives the same lower bound for its top Euler
coefficient, even when the line is not ample.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry
open scoped Topology

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [Infinite k] {N : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "P" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k))

set_option backward.isDefEq.respectTransparency false in
/-- A degree-`d` section lower bound yields the identical lower bound
on the pure Euler coefficient via projective perturbations. -/
theorem le_pure_eulerCoefficient_of_section_growth
    {X : Scheme.{u}} [X.Over S] (E : X ⟶ P) [IsClosedImmersion E] [E.IsOver S]
    {A H : LineBundleClass X} (M : InvertibleSheaf X) (hM : M.IsGloballyGenerated)
    (hClass : LineBundleClass.mk M = H)
    (hRay : ∀ s : ℕ, 0 < s → HasProjectivePower (k := k) (A ^ s * H))
    (Q : MvPolynomial (Fin 2) ℚ) (hQ : IsPairEulerPolynomial (k := k) A H N Q)
    (d : ℕ) (hD : Q.totalDegree ≤ d) (C : ℝ) (n₀ : ℕ)
    (hGrowth : ∀ n ≥ n₀, C * (n : ℝ) ^ d ≤ (lineBundleSectionFinrank k (A ^ n) : ℝ)) :
    C ≤ (polynomialRay ![(1 : ℝ), 0] (realEulerPolynomial Q)).coeff d := by
  have hProj : X.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k E
  let R := realEulerPolynomial Q
  let f (x : ℝ) := MvPolynomial.eval ![(1 : ℝ), x] (homogeneousComponent d R)
  have hR : R.totalDegree ≤ d := (totalDegree_realEulerPolynomial_le Q).trans hD
  have hEach (s : ℕ) (hs : 0 < s) : C ≤ f (1 / (s : ℝ)) := by
    let Y := polynomialRay ![(s : ℝ), 1] R
    let Z := Polynomial.C (C * (s : ℝ) ^ d) * Polynomial.X ^ d
    obtain ⟨n₁, hN⟩ := eventually_weightedSection_eq_polynomialRay E hQ s 1
      (by simpa only [pow_one] using hRay s hs)
    have hZ : Z.natDegree ≤ d := Polynomial.natDegree_C_mul_X_pow_le _ _
    have hY : Y.natDegree ≤ d := (natDegree_polynomialRay_le _ _).trans hR
    have hCompare := coeff_le_of_eventually_eval_le Z Y d hZ hY (max n₀ n₁)
      (fun n hn => by
        have hn₀ : n₀ ≤ s * n := ((le_max_left _ _).trans hn).trans (Nat.le_mul_of_pos_left _ hs)
        have hn₁ : n₁ ≤ n := (le_max_right _ _).trans hn
        have hSec := lineBundleSectionFinrank_le_of_globallyGenerated_twist (k := k)
          (A ^ (s * n)) (TauCeti.tensorPow M n) (hM.tensorPow n)
        rw [LineBundleClass.mk_tensorPow, hClass] at hSec
        have hSecR : (lineBundleSectionFinrank k (A ^ (s * n)) : ℝ) ≤
            (lineBundleSectionFinrank k (A ^ (s * n) * H ^ n) : ℝ) := by exact_mod_cast hSec
        have hVal : (lineBundleSectionFinrank k (A ^ (s * n) * H ^ n) : ℝ) = Y.eval (n : ℝ) := by
          simpa only [one_mul, Nat.cast_one] using hN n hn₁
        rw [← hVal]
        have hP : Z.eval (n : ℝ) = C * ((s * n : ℕ) : ℝ) ^ d := by
          simp only [Z, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Nat.cast_mul, mul_pow, mul_assoc]
        rw [hP]
        exact (hGrowth _ hn₀).trans hSecR)
    have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
    have hVec : (s : ℝ) • ![(1 : ℝ), 1 / (s : ℝ)] = ![(s : ℝ), 1] := by
      funext i
      fin_cases i <;> simp [smul_eq_mul, hs'.ne']
    have hLeading : Y.coeff d = (s : ℝ) ^ d * f (1 / (s : ℝ)) := by
      change (polynomialRay ![(s : ℝ), 1] R).coeff d = _
      rw [coeff_polynomialRay, ← hVec]
      exact (homogeneousComponent_isHomogeneous d R).eval_smul _ _
    rw [hLeading, show Z.coeff d = C * (s : ℝ) ^ d from by simp only [Z, Polynomial.coeff_C_mul_X_pow, ite_true]] at hCompare
    rw [mul_comm C] at hCompare
    exact le_of_mul_le_mul_left hCompare (pow_pos hs' _)
  have hF : Continuous f := by
    apply (MvPolynomial.continuous_eval (p := homogeneousComponent d R)).comp
    apply continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hT := hF.continuousAt.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  have hBound : ∀ᶠ s : ℕ in atTop, C ≤ f (1 / (s : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨1, fun s hs => hEach s (by omega)⟩
  rw [coeff_polynomialRay]
  exact ge_of_tendsto hT hBound

end
end GonalityDensity

#print axioms GonalityDensity.le_pure_eulerCoefficient_of_section_growth
