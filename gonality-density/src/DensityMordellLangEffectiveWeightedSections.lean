import DensityMordellLangWeightedGeometryFromFiniteOpen
import DensityMordellLangIntegralLeading

/-! # Effective rank growth for auxiliary sections on varying weighted products -/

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

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Explicit rank growth for the negatively twisted difference line. The
unit-weight top Euler coefficient is bounded below by the inverse factorial.
Factor degree caps control the cost of the negative twist. -/
theorem exists_effective_weighted_sections_of_unit_positive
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
    (β : Fin (n + 1) → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hFactors : ∀ i, (X i).left.IsProjectiveOver k ∧ ∃ T₀ : Polynomial ℝ,
      T₀.natDegree ≤ d i ∧ T₀.coeff (d i) ≤ β i ∧ ∃ n₀ : ℕ, ∀ m ≥ n₀,
        (overLineBundleSectionFinrank (X i)
          (LineBundleClass.pullback (e i).left (LineBundleClass.mk L) ^ m) : ℝ) = T₀.eval (m : ℝ))
    (hPos : letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
      ∀ Q : Polynomial ℚ, IsPowerEulerPolynomial (k := k) (N := N)
        (LineBundleClass.pullback (weightedAbelianDifference e (fun _ => 1)).left
          (differenceTargetClass (n := n) (LineBundleClass.mk L))) Q →
        0 < Q.coeff (∑ i, d i)) :
    letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
    let D := ∑ i, d i
    let B := (2 : ℝ) ^ D * ∏ i, β i
    let ε := min 1 (1 / (4 * (D.factorial : ℝ) * ((D : ℝ) * B * 2 ^ (D - 1) + 1)))
    0 < ε ∧ ε ≤ 1 ∧
      ∀ w : Fin (n + 1) → ℕ, (∀ i, 0 < w i) →
        ∃ (s : ℕ), 0 < s ∧ ∃ n₀ : ℕ,
          ∀ m ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ ε * ((s * m : ℕ) : ℝ) →
            1 / (8 * (D.factorial : ℝ)) * (∏ i, (w i : ℝ) ^ (2 * d i)) *
              ((s * m : ℕ) : ℝ) ^ D ≤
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
  intro D B ε
  let u := D - 1
  have hDu : u + 1 = D := by omega
  obtain ⟨c, _, _, hScale, _⟩ :=
    exists_weightedDifference_euler_ray_scaling_of_ample E hE hn d hd e he L hL hLA hSym hCube
  obtain ⟨Q₁, hQ₁d, hQ₁c, hQ₁⟩ := hScale (fun _ => 1)
  have hc : (1 / (D.factorial : ℚ)) ≤ c := by
    have hc₁ := reciprocal_factorial_le_coeff_of_intValues Q₁ D hQ₁d
      (fun z => ⟨_, hQ₁ z⟩) (hPos Q₁ hQ₁)
    change Q₁.coeff D = c * ∏ _i : Fin (n + 1), (1 : ℚ) ^ (2 * d _i) at hQ₁c
    simpa only [hQ₁c, one_pow, Finset.prod_const_one, mul_one] using hc₁
  have hcR : (1 / (D.factorial : ℝ)) ≤ (c : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hc
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using this
  have hfac : 0 < (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
  let b₀ := (D : ℝ) * B
  let a₀ := (1 / (D.factorial : ℝ)) / 2
  let K := b₀ * 2 ^ u + 1
  have hεForm : ε = min 1 (a₀ / (2 * K)) := by
    dsimp only [ε, a₀, K, b₀, u]
    congr 1
    field_simp
    ring
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => hβ i))
  choose T hTD hTC hTS using fun i => (hFactors i).2
  have hT₀ (i : Fin (n + 1)) : 0 ≤ (T i).coeff (d i) := by
    obtain ⟨z, hz⟩ := hTS i
    have hi := coeff_le_of_eventually_eval_le 0 (T i) (d i) (by simp) (hTD i) z
      (fun m hm => by rw [← hz m hm, Polynomial.eval_zero]; positivity)
    simpa only [Polynomial.coeff_zero] using hi
  have hb₀ : 0 ≤ b₀ := mul_nonneg (by positivity) hB
  have ha₀ : 0 < a₀ := half_pos (one_div_pos.mpr hfac)
  have hK : 0 < K := by unfold K; positivity
  have hε : 0 < ε := hεForm.symm ▸ lt_min zero_lt_one (div_pos ha₀ (by positivity))
  have hε₁ : ε ≤ 1 := hεForm.symm ▸ min_le_left _ _
  have hVol₀ : b₀ * ε * (2 : ℝ) ^ u ≤ a₀ / 2 := by
    calc
      _ = (b₀ * (2 : ℝ) ^ u) * ε := by ring
      _ ≤ K * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
      _ ≤ K * (a₀ / (2 * K)) := mul_le_mul_of_nonneg_left (hεForm.symm ▸ min_le_right _ _) hK.le
      _ = _ := by field_simp
  refine ⟨hε, hε₁, fun w hw => ?_⟩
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
    exact mul_lt_mul_of_pos_right ((half_lt_self (one_div_pos.mpr hfac)).trans_le hcR) hW
  have hLoss : (u + 1 : ℝ) * (polynomialRay ![(0 : ℝ), 1] (realEulerPolynomial P₀)).coeff
      (u + 1) ≤ b₀ * W := by
    have hNat : (u + 1 : ℝ) = (D : ℝ) := by exact_mod_cast hDu
    rw [hNat, hDu]
    have hAxis : ![(0 : ℝ), 1] = (fun i => (![(0 : ℚ), 1] i : ℝ)) := by
      funext i
      fin_cases i <;> simp
    rw [hAxis, coeff_polynomialRay_real]
    have hSect := eventually_section_eq_real_of_powerEulerPolynomial E hF hAxes.2
    have hExternal := coeff_weightedFactor_sectionPolynomial (fun i => (hFactors i).1) hn e w hw
      (LineBundleClass.mk L) hSym hCube T
      ((polynomialRay ![(0 : ℚ), 1] P₀).map (algebraMap ℚ ℝ)) d hTD hTS hSect
    have hUpper : ((polynomialRay ![(0 : ℚ), 1] P₀).coeff D : ℝ) ≤ B * W := by
      change (algebraMap ℚ ℝ) ((polynomialRay ![(0 : ℚ), 1] P₀).coeff D) ≤ _
      rw [← Polynomial.coeff_map, hExternal]
      exact weightedFactor_coefficientProduct_le w d (fun i => (T i).coeff (d i)) β hT₀ hTC
    exact (mul_le_mul_of_nonneg_left hUpper (Nat.cast_nonneg D)).trans_eq (by
      simp only [b₀, mul_assoc])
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
  have hForm : (a₀ * W) / 4 = 1 / (8 * (D.factorial : ℝ)) * W := by
    unfold a₀
    field_simp
    ring
  rw [hForm] at hh
  exact hh

end
end GonalityDensity

#print axioms GonalityDensity.exists_effective_weighted_sections_of_unit_positive
