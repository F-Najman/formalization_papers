import DensityMordellLangWeightedPureAmple
import DensityMordellLangWeightedSectionLower

/-!
# Uniform weighted section growth from the unit-weight intersection

The loss in the pure factor direction and the main Euler term have
the same weight scale. One negative twist parameter therefore works
for every positive weight vector. The remaining main input is strict
positivity of the ordinary unit-weight top Euler coefficient.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [Infinite k] {J : AbelianVariety k} {n N : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "P" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k))

theorem coeff_polynomialRay_real (w : Fin 2 → ℚ) (Q : MvPolynomial (Fin 2) ℚ)
    (d : ℕ) :
    (polynomialRay (fun i => (w i : ℝ)) (realEulerPolynomial Q)).coeff d =
      ((polynomialRay w Q).coeff d : ℝ) := by
  rw [coeff_polynomialRay, coeff_polynomialRay, realEulerPolynomial, ← map_homogeneousComponent]
  rw [MvPolynomial.eval_map]
  change _ = (algebraMap ℚ ℝ) (eval₂Hom (RingHom.id ℚ) w (homogeneousComponent d Q))
  rw [map_eval₂Hom, RingHom.comp_id]
  rfl

omit [Infinite k] in
theorem isPowerEulerPolynomial_axis {Y : Scheme.{u}} [Y.Over S]
    {a b : LineBundleClass Y} {Q : MvPolynomial (Fin 2) ℚ}
    (hQ : IsPairEulerPolynomial (k := k) a b N Q) :
    IsPowerEulerPolynomial (k := k) (N := N) a (polynomialRay ![(1 : ℚ), 0] Q) ∧
      IsPowerEulerPolynomial (k := k) (N := N) b (polynomialRay ![(0 : ℚ), 1] Q) := by
  constructor
  · intro m
    rw [eval_polynomialRay]
    have h : (fun i : Fin 2 => ![(1 : ℚ), 0] i * (m : ℚ)) =
        (fun i => (![m, (0 : ℤ)] i : ℚ)) := by
      funext i
      fin_cases i <;> simp
    rw [h, hQ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_zero, mul_one, eulerAt]
  · intro m
    rw [eval_polynomialRay]
    have h : (fun i : Fin 2 => ![(0 : ℚ), 1] i * (m : ℚ)) =
        (fun i => (![(0 : ℤ), m] i : ℚ)) := by
      funext i
      fin_cases i <;> simp
    rw [h, hQ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_zero, one_mul, eulerAt]

omit [Infinite k] in
theorem powerEulerPolynomial_unique {Y : Scheme.{u}} [Y.Over S]
    {a : LineBundleClass Y} {Q R : Polynomial ℚ}
    (hQ : IsPowerEulerPolynomial (k := k) (N := N) a Q)
    (hR : IsPowerEulerPolynomial (k := k) (N := N) a R) : Q = R := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hInj : Function.Injective (fun m : ℤ => (m : ℚ)) := Int.cast_injective
  refine (Set.infinite_range_of_injective hInj).mono ?_
  rintro _ ⟨m, rfl⟩
  exact (hQ m).trans (hR m).symm

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Uniform weighted growth for the negatively twisted difference line from
strict positivity for the unit-weight difference map. -/
theorem exists_uniform_weighted_sections_of_unit_positive
    {X : Fin (n + 1) → Over S}
    (E : (∏ᶜ X).left ⟶ P) [IsClosedImmersion E]
    (hE : E ≫ projToSpec k (Fin (N + 1) → k) = (∏ᶜ X).hom)
    (hn : 0 < n) (d : Fin (n + 1) → ℕ) (hD : 0 < ∑ i, d i)
    (hd : ∀ i, topologicalKrullDim (X i).left ≤ (d i : WithBot ℕ∞))
    (e : ∀ i, X i ⟶ G) (he : ∀ i, IsClosedImmersion (e i).left)
    (L : InvertibleSheaf J.toScheme) (hL : L.IsGloballyGenerated)
    (hLA : (LineBundleClass.mk L).IsAmple)
    (hSym : LineBundleClass.pullback (ι[G]).left (LineBundleClass.mk L) = LineBundleClass.mk L)
    (hCube : CubicalLineBundleClass J (LineBundleClass.mk L))
    (hPos : letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
      ∀ Q : Polynomial ℚ, IsPowerEulerPolynomial (k := k) (N := N)
        (LineBundleClass.pullback (weightedAbelianDifference e (fun _ => 1)).left
          (differenceTargetClass (n := n) (LineBundleClass.mk L))) Q →
        0 < Q.coeff (∑ i, d i)) :
    letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
      ∀ w : Fin (n + 1) → ℕ, (∀ i, 0 < w i) →
        ∃ (s : ℕ), 0 < s ∧ ∃ n₀ : ℕ, ∀ m ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ ε * ((s * m : ℕ) : ℝ) →
          C * (∏ i, (w i : ℝ) ^ (2 * d i)) * ((s * m : ℕ) : ℝ) ^ (∑ i, d i) ≤
            (lineBundleSectionFinrank k
              ((LineBundleClass.pullback (weightedAbelianDifference e w).left
                (differenceTargetClass (n := n) (LineBundleClass.mk L))) ^ (s * m) /
                  weightedFactorClass e w (LineBundleClass.mk L) ^ t) : ℝ) := by
  classical
  letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
  have hOver : E.IsOver S := by
    constructor
    rw [over_eq_projToSpec]
    exact hE
  let D := ∑ i, d i
  let u := D - 1
  have hDu : u + 1 = D := by omega
  obtain ⟨c, B, hB, hScale, hBnd⟩ :=
    exists_weightedDifference_euler_ray_scaling_of_ample E hE hn d hd e he L hL hLA hSym hCube
  obtain ⟨Q₁, hQ₁d, hQ₁c, hQ₁⟩ := hScale (fun _ => 1)
  have hc : 0 < c := by
    have h := hPos Q₁ hQ₁
    simpa only [hQ₁c, Nat.cast_one, one_pow, Finset.prod_const_one, mul_one] using h
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  let b₀ := (D : ℝ) * B
  let a₀ := (c : ℝ) / 2
  let K := b₀ * 2 ^ u + 1
  let ε := min 1 (a₀ / (2 * K))
  have hb₀ : 0 ≤ b₀ := mul_nonneg (by positivity) hB
  have ha₀ : 0 < a₀ := half_pos hcR
  have hK : 0 < K := by unfold K; positivity
  have hε : 0 < ε := lt_min zero_lt_one (div_pos ha₀ (by positivity))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hVol₀ : b₀ * ε * (2 : ℝ) ^ u ≤ a₀ / 2 := by
    calc
      _ = (b₀ * (2 : ℝ) ^ u) * ε := by ring
      _ ≤ K * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
      _ ≤ K * (a₀ / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = _ := by field_simp
  refine ⟨ε, a₀ / 4, hε, hε₁, by positivity, fun w hw => ?_⟩
  let W := ∏ i, (w i : ℝ) ^ (2 * d i)
  have hW : 0 < W := Finset.prod_pos fun i _ => pow_pos (by exact_mod_cast hw i) _
  let A := LineBundleClass.pullback (weightedAbelianDifference e w).left
    (differenceTargetClass (n := n) (LineBundleClass.mk L))
  let F := weightedFactorClass e w (LineBundleClass.mk L)
  obtain ⟨M, hM, hMC⟩ := globallyGeneratedClass_weightedDifference e w L hL
  obtain ⟨V, hVC, hV⟩ := exists_globallyGenerated_weighted_factor e w L hL
  obtain ⟨G₀, hG₀C, hG₀⟩ := exists_globallyGenerated_weighted_complement e w L hL hSym hCube
  obtain ⟨hF, hRay⟩ := hasProjectivePower_weightedFactor_and_perturbation hn d hd e he w hw
    (LineBundleClass.mk L) hLA hSym hCube M hM
  rw [show LineBundleClass.mk M = A from hMC] at hRay
  obtain ⟨_, hDim, _⟩ := proper_dim_ample_weightedFactor hn d hd e he w hw
    (LineBundleClass.mk L) hLA hSym hCube
  obtain ⟨P₀, hP₀d, hP₀⟩ := exists_isPairEulerPolynomial E D hDim M V hM hV
  rw [show LineBundleClass.mk M = A from hMC, show LineBundleClass.mk V = F from hVC] at hP₀
  obtain ⟨Q, _, hQc, hQ⟩ := hScale w
  have hAxes := isPowerEulerPolynomial_axis hP₀
  have hEq := powerEulerPolynomial_unique hAxes.1 hQ
  have hMain : a₀ * W < (polynomialRay ![(1 : ℝ), 0] (realEulerPolynomial P₀)).coeff (u + 1) := by
    rw [hDu]
    have hAxis : ![(1 : ℝ), 0] = (fun i => (![(1 : ℚ), 0] i : ℝ)) := by
      funext i
      fin_cases i <;> simp
    rw [hAxis, coeff_polynomialRay_real, hEq, hQc]
    push_cast
    exact mul_lt_mul_of_pos_right (half_lt_self hcR) hW
  have hLoss : (u + 1 : ℝ) * (polynomialRay ![(0 : ℝ), 1] (realEulerPolynomial P₀)).coeff
      (u + 1) ≤ b₀ * W := by
    have hNat : (u + 1 : ℝ) = (D : ℝ) := by exact_mod_cast hDu
    rw [hNat, hDu]
    have hAxis : ![(0 : ℝ), 1] = (fun i => (![(0 : ℚ), 1] i : ℝ)) := by
      funext i
      fin_cases i <;> simp
    rw [hAxis, coeff_polynomialRay_real]
    exact (mul_le_mul_of_nonneg_left (hBnd w hw _ hAxes.2) (Nat.cast_nonneg D)).trans_eq (by
      simp only [b₀, W, mul_assoc])
  have hVol : b₀ * W * ε * (2 : ℝ) ^ u ≤ (a₀ * W) / 2 := by
    calc
      _ = (b₀ * ε * (2 : ℝ) ^ u) * W := by ring
      _ ≤ (a₀ / 2) * W := mul_le_mul_of_nonneg_right hVol₀ hW.le
      _ = _ := by ring
  obtain ⟨s, hs, n₀, hSections⟩ :=
    exists_weighted_section_lower_bound E V G₀ hV hG₀ hVC hG₀C hF (fun t _ => hRay t)
      P₀ hP₀ u (hP₀d.trans (le_of_eq hDu.symm)) ε (a₀ * W) (b₀ * W)
      (mul_pos ha₀ hW) (mul_nonneg hb₀ hW.le) hε₁ hVol hMain hLoss
  refine ⟨s, hs, n₀, fun m hm t ht => ?_⟩
  have hh := hSections m hm t ht
  rw [hDu] at hh
  exact (show (a₀ / 4) * W = (a₀ * W) / 4 by ring) ▸ hh

end
end GonalityDensity

#print axioms GonalityDensity.exists_uniform_weighted_sections_of_unit_positive
#print axioms GonalityDensity.coeff_polynomialRay_real
#print axioms GonalityDensity.isPowerEulerPolynomial_axis
#print axioms GonalityDensity.powerEulerPolynomial_unique
