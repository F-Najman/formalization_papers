import DensityMordellLangEulerVolumeOrder
import DensityMordellLangWeightedDifferenceVolumePolynomial
import DensityMordellLangWeightedFactorVolume
import DensityMordellLangProjectiveHilbertPowers
import DensityMordellLangLeadingOrder

/-!
# Uniform bound for the weighted difference Euler coefficient

The pullbacks by the weighted difference and sum multiply to the square
of the weighted external polarization. Cartier positivity bounds the
leading Euler coefficient of the difference by the leading coefficient
of that square.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [Infinite k] {J : AbelianVariety k} {n N : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "P[" t "]" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin ((t : ℕ) + 1) → k))

private theorem globallyGeneratedClass_prod {X : Scheme.{u}} {I : Type*}
    (s : Finset I) (a : I → LineBundleClass X)
    (h : ∀ i ∈ s, globallyGeneratedClass (a i)) : globallyGeneratedClass (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨InvertibleSheaf.trivial X, InvertibleSheaf.isGloballyGenerated_trivial X, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact globallyGeneratedClass_mul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem globallyGeneratedClass_finsetProd {X : Scheme.{u}} {I : Type*}
    (s : Finset I) (a : I → LineBundleClass X)
    (h : ∀ i ∈ s, globallyGeneratedClass (a i)) : globallyGeneratedClass (∏ i ∈ s, a i) :=
  globallyGeneratedClass_prod s a h

omit [Infinite k] in
theorem globallyGeneratedClass_weightedDifference {X : Fin (n + 1) → Over S}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ)
    (L : InvertibleSheaf J.toScheme) (hL : L.IsGloballyGenerated) :
    globallyGeneratedClass (LineBundleClass.pullback (weightedAbelianDifference e w).left
      (differenceTargetClass (n := n) (LineBundleClass.mk L))) := by
  apply globallyGeneratedClass_pullback
  unfold differenceTargetClass
  exact globallyGeneratedClass_prod _ _ fun i _ =>
    globallyGeneratedClass_pullback _ ⟨L, hL, rfl⟩

theorem exists_isPowerEulerPolynomial_globallyGenerated
    {X : Scheme.{u}} [X.Over S] (e : X ⟶ P[N]) [IsClosedImmersion e] [e.IsOver S]
    (d : ℕ) (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (a : LineBundleClass X) (ha : globallyGeneratedClass a) :
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧ IsPowerEulerPolynomial (k := k) (N := N) a Q := by
  obtain ⟨L, hL, rfl⟩ := ha
  obtain ⟨R, hR, hEval⟩ := exists_eulerPolynomial_globallyGenerated (r := 1) d e hd
    (fun _ => L) (fun _ => hL)
  refine ⟨polynomialRay (fun _ => 1) R, (natDegree_polynomialRay_le _ _).trans hR, fun m => ?_⟩
  rw [eval_polynomialRay]
  simpa only [one_mul, eulerTwists, Fin.prod_univ_one, eulerAt] using hEval (fun _ => m)

omit [Infinite k] in
theorem powerEulerPolynomial_pow
    {X : Scheme.{u}} [X.Over S] {a : LineBundleClass X}
    {Q : Polynomial ℚ} (hQ : IsPowerEulerPolynomial (k := k) (N := N) a Q) (r : ℕ) :
    IsPowerEulerPolynomial (k := k) (N := N) (a ^ r) (scaledArgumentPolynomial Q r) := by
  intro m
  rw [eval_scaledArgumentPolynomial]
  have h := hQ ((r : ℤ) * m)
  rw [Int.cast_mul, Int.cast_natCast] at h
  rw [h, zpow_mul, zpow_natCast]

omit [Infinite k] in
theorem eventually_section_eq_real_of_powerEulerPolynomial
    {X : Scheme.{u}} [X.Over S] (e : X ⟶ P[N]) [IsClosedImmersion e]
    {a : LineBundleClass X} (hA : HasProjectivePower (k := k) a) {Q : Polynomial ℚ}
    (hQ : IsPowerEulerPolynomial (k := k) (N := N) a Q) :
    ∃ z : ℕ, ∀ m ≥ z, (lineBundleSectionFinrank k (a ^ m) : ℝ) =
      (Q.map (algebraMap ℚ ℝ)).eval (m : ℝ) := by
  obtain ⟨z, hz⟩ := exists_lineBundleSectionFinrank_eq_eulerCharBelow_of_projectivePower hA N e
  refine ⟨z, fun m hm => ?_⟩
  have h : Q.eval (m : ℚ) = (lineBundleSectionFinrank k (a ^ m) : ℚ) := by
    have h := hQ (m : ℤ)
    simpa only [Int.cast_natCast, zpow_natCast, eulerAt, ← hz m hm] using h
  have hCast : (Q.map (algebraMap ℚ ℝ)).eval (m : ℝ) =
      (algebraMap ℚ ℝ) (Q.eval (m : ℚ)) := by
    rw [Polynomial.eval_map]
    have hc := Polynomial.hom_eval₂ Q (RingHom.id ℚ) (algebraMap ℚ ℝ) (m : ℚ)
    simpa only [Polynomial.eval₂_id, RingHom.comp_id, map_natCast] using hc.symm
  rw [hCast, h]
  norm_cast

set_option backward.isDefEq.respectTransparency false in
/-- The leading difference coefficient is bounded by the leading
coefficient of the square of the weighted external line. -/
theorem coeff_weightedDifference_le_scaled_weightedFactor
    {X : Fin (n + 1) → Over S} [((∏ᶜ X).left).Over S]
    (E : (∏ᶜ X).left ⟶ P[N]) [IsClosedImmersion E] [E.IsOver S]
    (d : ℕ) (hd : topologicalKrullDim (∏ᶜ X).left ≤ (d : WithBot ℕ∞))
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ)
    (L : InvertibleSheaf J.toScheme) (hL : L.IsGloballyGenerated)
    (hSym : LineBundleClass.pullback (ι[G]).left (LineBundleClass.mk L) = LineBundleClass.mk L)
    (hCube : CubicalLineBundleClass J (LineBundleClass.mk L))
    (Q R : Polynomial ℚ) (hQd : Q.natDegree ≤ d) (hRd : R.natDegree ≤ d)
    (hQ : IsPowerEulerPolynomial (k := k) (N := N)
      (LineBundleClass.pullback (weightedAbelianDifference e w).left
        (differenceTargetClass (n := n) (LineBundleClass.mk L))) Q)
    (hR : IsPowerEulerPolynomial (k := k) (N := N)
      (weightedFactorClass e w (LineBundleClass.mk L)) R) :
    0 ≤ Q.coeff d ∧ Q.coeff d ≤ (2 : ℚ) ^ d * R.coeff d := by
  let A := LineBundleClass.pullback (weightedAbelianDifference e w).left
    (differenceTargetClass (n := n) (LineBundleClass.mk L))
  let F := weightedFactorClass e w (LineBundleClass.mk L)
  let B := F ^ 2 / A
  have hA : globallyGeneratedClass A := globallyGeneratedClass_weightedDifference e w L hL
  obtain ⟨M, hM, hGen⟩ := exists_globallyGenerated_weighted_complement e w L hL hSym hCube
  have hB : globallyGeneratedClass B := ⟨M, hGen, hM⟩
  have hMul : A * B = F ^ 2 := by
    change A * (F ^ 2 / A) = _
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm A, mul_assoc, mul_inv_cancel, mul_one]
  have hR₂ := powerEulerPolynomial_pow hR 2
  change IsPowerEulerPolynomial (k := k) (N := N) (F ^ 2) _ at hR₂
  rw [← hMul] at hR₂
  have hLe := coeff_le_of_globallyGenerated_complement E d hd hA hB Q _ hQ hR₂ hQd
    ((natDegree_scaledArgumentPolynomial_le _ _).trans hRd)
  rw [coeff_scaledArgumentPolynomial] at hLe
  exact ⟨coeff_nonneg_of_globallyGeneratedClass E d hd hA Q hQ hQd, hLe⟩

end
end GonalityDensity

#print axioms GonalityDensity.globallyGeneratedClass_weightedDifference
#print axioms GonalityDensity.exists_isPowerEulerPolynomial_globallyGenerated
#print axioms GonalityDensity.coeff_weightedDifference_le_scaled_weightedFactor
#print axioms GonalityDensity.globallyGeneratedClass_finsetProd
