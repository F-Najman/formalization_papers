import DensityMordellLangAmpleProjectivePower
import DensityMordellLangExternalAmpleFinite
import DensityMordellLangWeightedDifferenceUniformScaling

/-!
# Actual ampleness and Hilbert scaling for weighted products

The square weights preserve ampleness on every factor. Both ordinary
projective powers and the projective powers used for the positive
perturbations are supplied by the actual projective embeddings.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {J : AbelianVariety k} {n : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "P[" t "]" => Proj (homogeneousSubmodule k (Fin ((t : ℕ) + 1) → k))

set_option backward.isDefEq.respectTransparency false in
theorem proper_dim_ample_weightedFactor {X : Fin (n + 1) → Over S} (hn : 0 < n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, topologicalKrullDim (X i).left ≤ (d i : WithBot ℕ∞))
    (e : ∀ i, X i ⟶ G) (he : ∀ i, IsClosedImmersion (e i).left)
    (w : Fin (n + 1) → ℕ) (hw : ∀ i, 0 < w i)
    (L : LineBundleClass J.toScheme) (hL : L.IsAmple)
    (hSym : LineBundleClass.pullback (ι[G]).left L = L) (hCube : CubicalLineBundleClass J L) :
    IsProper (∏ᶜ X).hom ∧
      topologicalKrullDim (∏ᶜ X).left ≤ ((∑ i, d i : ℕ) : WithBot ℕ∞) ∧
      (weightedFactorClass e w L).IsAmple := by
  rw [weightedFactorClass_eq_external e w L hSym hCube]
  have hX (i : Fin (n + 1)) : IsProper (X i).hom := by
    have : IsClosedImmersion (e i).left := he i
    rw [← Over.w (e i)]
    infer_instance
  apply proper_dim_ample_external_prod X hX d hd
  intro i
  have : IsClosedImmersion (e i).left := he i
  exact (hL.pullback (e i).left).pow
    (Nat.mul_pos (pow_pos (hw i) _) (adjacentFactorMultiplicity_pos hn i))

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem hasProjectivePower_weightedFactor_and_perturbation
    {X : Fin (n + 1) → Over S} (hn : 0 < n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, topologicalKrullDim (X i).left ≤ (d i : WithBot ℕ∞))
    (e : ∀ i, X i ⟶ G) (he : ∀ i, IsClosedImmersion (e i).left)
    (w : Fin (n + 1) → ℕ) (hw : ∀ i, 0 < w i)
    (L : LineBundleClass J.toScheme) (hL : L.IsAmple)
    (hSym : LineBundleClass.pullback (ι[G]).left L = L) (hCube : CubicalLineBundleClass J L)
    (B : InvertibleSheaf (∏ᶜ X).left) (hB : B.IsGloballyGenerated) :
    letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
    let F := weightedFactorClass e w L
    HasProjectivePower (k := k) F ∧ ∀ s : ℕ, HasProjectivePower (k := k) ((LineBundleClass.mk B) ^ s * F) := by
  letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
  obtain ⟨hProper, _, hF⟩ := proper_dim_ample_weightedFactor hn d hd e he w hw L hL hSym hCube
  have : IsProper ((∏ᶜ X).left ↘ S) := hProper
  refine ⟨hasProjectivePower_of_isAmple hF, fun s => hasProjectivePower_of_isAmple (k := k) ?_⟩
  simpa only [LineBundleClass.mk_tensorPow, mul_comm] using
    hF.mul_mk_of_isGloballyGenerated (hB.tensorPow s)

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_weightedDifference_euler_ray_scaling_of_ample [Infinite k]
    {X : Fin (n + 1) → Over S} {N : ℕ}
    (E : (∏ᶜ X).left ⟶ P[N]) [IsClosedImmersion E]
    (hE : E ≫ projToSpec k (Fin (N + 1) → k) = (∏ᶜ X).hom)
    (hn : 0 < n) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, topologicalKrullDim (X i).left ≤ (d i : WithBot ℕ∞))
    (e : ∀ i, X i ⟶ G) (he : ∀ i, IsClosedImmersion (e i).left)
    (L : InvertibleSheaf J.toScheme) (hL : L.IsGloballyGenerated)
    (hLA : (LineBundleClass.mk L).IsAmple)
    (hSym : LineBundleClass.pullback (ι[G]).left (LineBundleClass.mk L) = LineBundleClass.mk L)
    (hCube : CubicalLineBundleClass J (LineBundleClass.mk L)) :
    letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
    let D := ∑ i, d i
    ∃ c : ℚ, ∃ B : ℝ, 0 ≤ B ∧
      (∀ w : Fin (n + 1) → ℕ, ∃ Q : Polynomial ℚ, Q.natDegree ≤ D ∧
        Q.coeff D = c * ∏ i, (w i : ℚ) ^ (2 * d i) ∧
        IsPowerEulerPolynomial (k := k) (N := N)
          (LineBundleClass.pullback (weightedAbelianDifference e w).left
            (differenceTargetClass (n := n) (LineBundleClass.mk L))) Q) ∧
      (∀ w : Fin (n + 1) → ℕ, (∀ i, 0 < w i) → ∀ R : Polynomial ℚ,
        IsPowerEulerPolynomial (k := k) (N := N) (weightedFactorClass e w (LineBundleClass.mk L)) R →
        (R.coeff D : ℝ) ≤ B * ∏ i, (w i : ℝ) ^ (2 * d i)) := by
  classical
  letI : ((∏ᶜ X).left).Over S := ⟨(∏ᶜ X).hom⟩
  let F (i : Fin (n + 1)) := LineBundleClass.pullback (e i).left (LineBundleClass.mk L)
  have hAux (w : Fin (n + 1) → ℕ) (hw : ∀ i, 0 < w i) :=
    proper_dim_ample_weightedFactor hn d hd e he w hw (LineBundleClass.mk L) hLA hSym hCube
  obtain ⟨hP, hDim, hU⟩ := hAux (fun _ => 1) (fun _ => Nat.one_pos)
  have : IsProper ((∏ᶜ X).left ↘ S) := hP
  obtain ⟨A, hA, hAG⟩ := exists_globallyGenerated_weighted_factor e (fun _ => 1) L hL
  have hAA : (LineBundleClass.mk A).IsAmple := hA ▸ hU
  have hF (i : Fin (n + 1)) : letI : (X i).left.Over S := ⟨(X i).hom⟩;
      (X i).left.IsProjectiveOver k ∧ ∃ T : Polynomial ℝ, T.natDegree ≤ d i ∧
        ∃ z : ℕ, ∀ m ≥ z, (overLineBundleSectionFinrank (X i) (F i ^ m) : ℝ) = T.eval (m : ℝ) := by
    letI : (X i).left.Over S := ⟨(X i).hom⟩
    have : IsProper ((X i).left ↘ S) := by
      change IsProper (X i).hom
      rw [← Over.w (e i)]
      have : IsClosedImmersion (e i).left := he i
      infer_instance
    have : IsClosedImmersion (e i).left := he i
    have hFA : (F i).IsAmple := hLA.pullback (e i).left
    obtain ⟨r, hr, M, j, hj, hjO, hLine⟩ := exists_ample_projectivePower_over (k := k) hFA
    have hp : (X i).left.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k j
    have hFG : globallyGeneratedClass (F i) :=
      globallyGeneratedClass_pullback _ ⟨L, hL, rfl⟩
    obtain ⟨T, hTd, hTE⟩ := exists_isPowerEulerPolynomial_globallyGenerated j (d i) (hd i) (F i) hFG
    have hM : HasProjectivePower (k := k) (F i) := ⟨r, hr, M, j, hj, hLine⟩
    refine ⟨hp, T.map (algebraMap ℚ ℝ), Polynomial.natDegree_map_le.trans hTd, ?_⟩
    exact eventually_section_eq_real_of_powerEulerPolynomial j hM hTE
  choose T hTd hTS using fun i => (hF i).2
  let D := ∑ i, d i
  have hOver : E.IsOver S := by
    constructor
    rw [over_eq_projToSpec]
    exact hE
  have hProj (w : Fin (n + 1) → ℕ) (hw : ∀ i, 0 < w i) :
      HasProjectivePower (k := k) (weightedFactorClass e w (LineBundleClass.mk L)) :=
    hasProjectivePower_of_isAmple (hAux w hw).2.2
  have hT₀ (i : Fin (n + 1)) : 0 ≤ (T i).coeff (d i) := by
    obtain ⟨z, hz⟩ := hTS i
    have hi := coeff_le_of_eventually_eval_le 0 (T i) (d i) (by simp) (hTd i) z
      (fun m hm => by rw [← hz m hm, Polynomial.eval_zero]; positivity)
    simpa only [Polynomial.coeff_zero] using hi
  let B := (2 : ℝ) ^ D * ∏ i, (T i).coeff (d i)
  obtain ⟨c, hc⟩ := exists_weightedDifference_euler_ray_scaling_of_factor_sections
    (fun i => (hF i).1) E hE hn d hDim A hAA hAG e L hL hSym hCube hProj T hTd hTS
  refine ⟨c, B, ?_, hc, fun w hw R hR => ?_⟩
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hT₀ i)
  · have hSect := eventually_section_eq_real_of_powerEulerPolynomial E (hProj w hw) hR
    have hExternal := coeff_weightedFactor_sectionPolynomial (fun i => (hF i).1) hn e w hw
      (LineBundleClass.mk L) hSym hCube T (R.map (algebraMap ℚ ℝ)) d hTd hTS hSect
    change (algebraMap ℚ ℝ) (R.coeff D) ≤ _
    rw [← Polynomial.coeff_map]
    change (R.map (algebraMap ℚ ℝ)).coeff (∑ i, d i) ≤ _
    rw [hExternal]
    exact weightedFactor_coefficientProduct_le w d (fun i => (T i).coeff (d i))
      (fun i => (T i).coeff (d i)) hT₀ (fun _ => le_rfl)

end
end GonalityDensity

#print axioms GonalityDensity.proper_dim_ample_weightedFactor
#print axioms GonalityDensity.hasProjectivePower_weightedFactor_and_perturbation
#print axioms GonalityDensity.exists_weightedDifference_euler_ray_scaling_of_ample
