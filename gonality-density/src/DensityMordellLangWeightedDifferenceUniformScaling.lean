import DensityMordellLangWeightedDifferenceVolumeBound

/-!
# Uniform scaling of the weighted difference Euler coefficient

The globally generated comparison and the external Hilbert polynomial
give one bound valid for every positive weight vector. This supplies
the positive-integer grid hypothesis in the scaling theorem.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [Infinite k] {J : AbelianVariety k} {n N : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "P" => Proj (homogeneousSubmodule k (Fin (N + 1) → k))

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted difference Euler coefficient scales as the product
of the square weights raised to the dimensions of the factors. The
section and projective hypotheses are only about pure polarizations. -/
theorem exists_weightedDifference_euler_ray_scaling_of_factor_sections
    {X : Fin (n + 1) → Over S}
    (hX : ∀ i, letI : (X i).left.Over S := ⟨(X i).hom⟩; (X i).left.IsProjectiveOver k)
    (E : (∏ᶜ X).left ⟶ P) [IsClosedImmersion E]
    (hE : E ≫ projToSpec k (Fin (N + 1) → k) = (∏ᶜ X).hom)
    (hn : 0 < n) (d : Fin (n + 1) → ℕ)
    (hd : topologicalKrullDim (∏ᶜ X).left ≤ ((∑ i, d i : ℕ) : WithBot ℕ∞))
    (A : InvertibleSheaf (∏ᶜ X).left) (hA : (LineBundleClass.mk A).IsAmple)
    (hAG : A.IsGloballyGenerated)
    (e : ∀ i, X i ⟶ G) (L : InvertibleSheaf J.toScheme) (hL : L.IsGloballyGenerated)
    (hSym : LineBundleClass.pullback (ι[G]).left (LineBundleClass.mk L) = LineBundleClass.mk L)
    (hCube : CubicalLineBundleClass J (LineBundleClass.mk L))
    (hProj : ∀ w : Fin (n + 1) → ℕ, (∀ i, 0 < w i) →
      HasProjectivePower (k := k) (weightedFactorClass e w (LineBundleClass.mk L)))
    (T : Fin (n + 1) → Polynomial ℝ)
    (hTd : ∀ i, (T i).natDegree ≤ d i)
    (hT : ∀ i, ∃ n₀ : ℕ, ∀ m ≥ n₀, (overLineBundleSectionFinrank (X i)
      ((LineBundleClass.pullback (e i).left (LineBundleClass.mk L)) ^ m) : ℝ) = (T i).eval (m : ℝ)) :
    letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
    ∃ c : ℚ, ∀ w : Fin (n + 1) → ℕ, ∃ Q : Polynomial ℚ, Q.natDegree ≤ ∑ i, d i ∧
      Q.coeff (∑ i, d i) = c * ∏ i, (w i : ℚ) ^ (2 * d i) ∧
      IsPowerEulerPolynomial (k := k) (N := N)
        (LineBundleClass.pullback (weightedAbelianDifference e w).left
          (differenceTargetClass (n := n) (LineBundleClass.mk L))) Q := by
  classical
  letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
  have hES : E.IsOver S := by
    constructor
    rw [over_eq_projToSpec]
    exact hE
  let D := ∑ i, d i
  have hT₀ (i : Fin (n + 1)) : 0 ≤ (T i).coeff (d i) := by
    obtain ⟨z, hz⟩ := hT i
    have hi := coeff_le_of_eventually_eval_le 0 (T i) (d i) (by simp) (hTd i) z
      (fun m hm => by rw [← hz m hm, Polynomial.eval_zero]; positivity)
    simpa only [Polynomial.coeff_zero] using hi
  let C := (4 : ℝ) ^ D * ∏ i, (T i).coeff (d i)
  have hSum : (∑ i, 2 * d i) = 2 * D := by simp only [D, Finset.mul_sum]
  apply exists_weightedDifference_euler_ray_scaling E D hd A hA hAG e (LineBundleClass.mk L)
    hSym hCube (fun i => 2 * d i) hSum C
  intro w hw Q hQd hQ
  let F := weightedFactorClass e w (LineBundleClass.mk L)
  obtain ⟨K, hK, hKG⟩ := exists_globallyGenerated_weighted_factor e w L hL
  obtain ⟨R, hRd, hR⟩ := exists_isPowerEulerPolynomial_globallyGenerated E D hd F ⟨K, hKG, hK⟩
  have hSect := eventually_section_eq_real_of_powerEulerPolynomial E (hProj w hw) hR
  let R₀ := R.map (algebraMap ℚ ℝ)
  have hExternal := coeff_weightedFactor_sectionPolynomial hX hn e w hw (LineBundleClass.mk L)
    hSym hCube T R₀ d hTd hT hSect
  have hRBound := weightedFactor_coefficientProduct_le w d
    (fun i => (T i).coeff (d i)) (fun i => (T i).coeff (d i)) hT₀ (fun _ => le_rfl)
  have hRLeading : (R.coeff D : ℝ) ≤ (2 : ℝ) ^ D * (∏ i, (T i).coeff (d i)) *
      ∏ i, (w i : ℝ) ^ (2 * d i) := by
    change (algebraMap ℚ ℝ) (R.coeff D) ≤ _
    rw [← Polynomial.coeff_map]
    change R₀.coeff D ≤ _
    rw [hExternal]
    exact hRBound
  obtain ⟨hQ₀, hQBound⟩ := coeff_weightedDifference_le_scaled_weightedFactor E D hd e w L hL
    hSym hCube Q R hQd hRd hQ hR
  rw [abs_of_nonneg (by exact_mod_cast hQ₀)]
  calc
    _ ≤ (2 : ℝ) ^ D * (R.coeff D : ℝ) := by exact_mod_cast hQBound
    _ ≤ (2 : ℝ) ^ D * ((2 : ℝ) ^ D * (∏ i, (T i).coeff (d i)) *
        ∏ i, (w i : ℝ) ^ (2 * d i)) := mul_le_mul_of_nonneg_left hRLeading (by positivity)
    _ = C * ∏ i, (w i : ℝ) ^ (2 * d i) := by
      unfold C
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      ring

end
end GonalityDensity

#print axioms GonalityDensity.exists_weightedDifference_euler_ray_scaling_of_factor_sections
