import DensityMordellLangLiteralAuxiliaryNumerators
import DensityMordellLangWeightedMonomialTensorValues
import DensityMordellLangMonomialChartWords

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Cube AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Finset MvPolynomial
open scoped BigOperators MonObj

namespace GonalityDensity

universe u v

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient of a global section along a generating chart
trivialization determines the section on an integral scheme. -/
theorem lineChartValue_injective_of_isIntegral
    {Y : Scheme.{u}} [IsIntegral Y]
    (E : InvertibleSheaf Y) {U : Y.Opens} [Nonempty U] (b : Γ(E.obj,U))
    (h : U ≤ E.obj.nonvanishingLocus b) :
    Function.Injective (lineChartValue E b h) := by
  intro u v huv
  apply E.map_injective_of_isIntegral U.leTop
  rw [← lineChartValue_smul E b h u, ← lineChartValue_smul E b h v, huv]

theorem lineChartValue_zero {Y : Scheme.{u}}
    (E : InvertibleSheaf Y) {U : Y.Opens} (b : Γ(E.obj,U))
    (h : U ≤ E.obj.nonvanishingLocus b) : lineChartValue E b h 0 = 0 := by
  apply injective_smul_of_le_nonvanishingLocus h
  change _ • b = (0 : Γ(Y,U)) • b
  rw [lineChartValue_smul, map_zero, zero_smul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The literal polynomials obtained by unpacking the normalized tuple
are the actual chart values in the factor tensor. One numerator has
nonzero value as soon as the global tuple is nonzero. -/
theorem exists_literalNumerator_genericValue
    (D : AbelianProjectiveHeightData J) {n N : ℕ}
    (X : Fin (n+1) → Over B) [IsIntegral (∏ᶜ X).left]
    (e : ∀ i, X i ⟶ J.toOver)
    (idx : Fin (N+2) ≃ D.index) (c : Fin (n+1) → Fin (N+2))
    (U : ∀ i, (X i).left.Opens)
    (hU : ∀ i, U i = ((e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx)
      ⁻¹ᵁ standardFormChart (k := k) (c i))
    (hAff : ∀ i, IsAffineOpen (U i))
    (hNe : Nonempty (finProductAffineBox (n+1) X U))
    (K : Fin (n+1) → CommAlgCat.{u} k)
    (ρ₀ : ∀ i, Sec (X i).hom (U i) →ₐ[k] K i) (hρ₀ : ∀ i, Function.Injective (ρ₀ i))
    (w : Fin (n+1) → ℕ) (s t : ℕ) {I : Type v} [DecidableEq I] {J₀ : Type u} [Fintype J₀]
    (a : J₀ ↪ I × (∀ i, Sym (Fin (N+2)) (weightedAuxiliaryMultidegree w s t i)))
    (z : J₀ → k) :
    let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
    let Y := (∏ᶜ X).left
    letI : Y.Over B := ⟨(∏ᶜ X).hom⟩
    let W := finProductAffineBox (n+1) X U
    let E := weightedAuxiliaryExternalLine e w s t j
    let d := weightedAuxiliaryMultidegree w s t
    let V (h : Σ _ : Fin (n+1), D.index) : finFieldTensor k (n+1) K :=
      finFieldTensorInclude k (n+1) K h.1
        (ρ₀ h.1 (((e h.1).left ≫ j).appLE _ (U h.1) (hU h.1).le
          (homogeneousFormChartRatio (c h.1) (projectiveCoordinatePower 1 (idx.symm h.2)))))
    let num (f : I) := ∑ x, if (a x).1 = f then z x •
      weightedAuxiliaryExternalMonomial j e w s t (a x).2 else 0
    ∃ (ρ : Sec (∏ᶜ X).hom W →ₐ[k] finFieldTensor k (n+1) K)
      (bE : Γ(E.obj,W)) (hE : W ≤ E.obj.nonvanishingLocus bE),
      Function.Injective ρ ∧
      (∀ i z, ρ (pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
        (finProductAffineBox_le X U i) z) = finFieldTensorInclude k (n+1) K i (ρ₀ i z)) ∧
      (∀ f, ρ (lineChartValue E bE hE (num f)) = aeval V (literalAuxiliaryNumerator d idx a z f)) ∧
      ((∃ f, num f ≠ 0) ↔ ∃ f, aeval V (literalAuxiliaryNumerator d idx a z f) ≠ 0) := by
  classical
  let := D.finiteIndex
  dsimp only
  let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  let Y := (∏ᶜ X).left
  let : Y.Over B := ⟨(∏ᶜ X).hom⟩
  let W := finProductAffineBox (n+1) X U
  let E := weightedAuxiliaryExternalLine e w s t j
  let d := weightedAuxiliaryMultidegree w s t
  let V (h : Σ _ : Fin (n+1), D.index) : finFieldTensor k (n+1) K :=
    finFieldTensorInclude k (n+1) K h.1
      (ρ₀ h.1 (((e h.1).left ≫ j).appLE _ (U h.1) (hU h.1).le
        (homogeneousFormChartRatio (c h.1) (projectiveCoordinatePower 1 (idx.symm h.2)))))
  let num (f : I) := ∑ x, if (a x).1 = f then z x •
    weightedAuxiliaryExternalMonomial j e w s t (a x).2 else 0
  obtain ⟨ρ,hρ,hPres,bE,hE,hVal⟩ :=
    exists_weightedAuxiliaryExternalMonomial_tensorValues j e w s t c K U hU hAff ρ₀ hρ₀
  have hC (r : k) : ρ (((Y.baseRingToStructurePresheaf k).app (op W)) r) =
      algebraMap k (finFieldTensor k (n+1) K) r := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    exact ρ.commutes r
  have hEval (f : I) : ρ (lineChartValue E bE hE (num f)) =
      aeval V (literalAuxiliaryNumerator d idx a z f) := by
    have hg : num f = ∑ x, (if (a x).1 = f then z x else 0) •
        weightedAuxiliaryExternalMonomial j e w s t (a x).2 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (a i).1 = f <;> simp [h]
    rw [hg, lineChartValue_baseSum, map_sum, aeval_literalAuxiliaryNumerator]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_mul,hC,hVal]
    by_cases h : (a x).1 = f
    · rw [ite_eq_left h,ite_eq_left h,Algebra.smul_def]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [homogeneousFormChartRatio_monomialWord, map_multiset_prod, map_multiset_prod, map_multiset_prod]
      simp only [Multiset.map_map]
      apply congrArg Multiset.prod
      apply Multiset.map_congr rfl
      intro l _
      dsimp only [V,Function.comp_apply]
      rw [idx.symm_apply_apply]
    · rw [ite_eq_right h, ite_eq_right h, map_zero, zero_mul]
  have : Nonempty W := hNe
  refine ⟨ρ,bE,hE,hρ,hPres,hEval,?_⟩
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,fun he => hf ?_⟩
    apply lineChartValue_injective_of_isIntegral E bE hE
    apply hρ
    rw [hEval f,he,lineChartValue_zero,map_zero]
  · rintro ⟨f,hf⟩
    refine ⟨f,fun he => hf ?_⟩
    change num f = 0 at he
    rw [← hEval f,he,lineChartValue_zero,map_zero]

end GonalityDensity

#print axioms GonalityDensity.exists_literalNumerator_genericValue
