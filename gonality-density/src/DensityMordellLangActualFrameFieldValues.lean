import DensityMordellLangFaithfulChartPoint
import DensityMordellLangReindexedLinearProjectiveChartOver
import DensityMordellLangDyadicFrameTensorEvaluation

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.SymmetricAlgebra
open scoped BigOperators

namespace GonalityDensity

universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The actual cleared ratios of a frame are evaluated by the coordinate
ratios of the extension-valued image points, with the common clearing
factor preserved exactly. -/
theorem affineChartFieldPoint_clearedFrameValue
    {W : Y.Opens} (hW : IsAffineOpen W) (f : Γ(Y,W) →+* L)
    (b : Γ(Y,W)) (hb : f b ≠ 0) {n N d m : ℕ}
    (g : Fin n → (Y ⟶ Proj (homogeneousSubmodule k (Fin (N+1) → k))))
    {σ : Type u} (e : Fin (N+1) ≃ σ) (c : Fin n → Fin (N+1))
    (hv : ∀ i, Y.basicOpen b ≤ (g i) ⁻¹ᵁ standardFormChart (k := k) (c i))
    (v : Fin n → σ → L) (hV : ∀ i, v i ≠ 0)
    (hg : ∀ i, affineChartFieldPoint hW f ≫ g i =
      polynomialProjectivePointOver (k := k) (v i) (hV i) ≫ polynomialProjToFinLinear (k := k) e)
    (C : (Fin n → Fin (N+1)) → Γ(Y,W))
    (hC : ∀ a, let res := (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
      res (C a) = (∏ i, (g i).appLE _ _ (hv i) (homogeneousFormChartRatio (c i)
        (projectiveCoordinatePower d (a i)))) * (res b)^m) :
    (∀ i, v i (e (c i)) ≠ 0) ∧
      ∀ a, f (C a) = (f b)^m * ∏ i, (v i (e (a i)))^d / (v i (e (c i)))^d := by
  let q := affineChartFieldPoint hW f
  let V := Y.basicOpen b
  let res := (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
  obtain ⟨hU,hEval⟩ := affineChartFieldPoint_eval_basicOpen hW f b hb
  let ψ := (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.comp (q.appLE V ⊤ hU).hom
  have he (z : Γ(Y,W)) : ψ (res z) = f z := DFunLike.congr_fun hEval z
  have hq (i : Fin n) : ⊤ ≤ (q ≫ g i) ⁻¹ᵁ standardFormChart (k := k) (c i) :=
    hU.trans ((Opens.map q.base).map (homOfLE (hv i))).le
  have hu (i : Fin n) : ⊤ ≤ (polynomialProjectivePointOver (k := k) (v i) (hV i) ≫
      polynomialProjToFinLinear (k := k) e) ⁻¹ᵁ standardFormChart (k := k) (c i) :=
    hg i ▸ hq i
  have hn (i : Fin n) : v i (e (c i)) ≠ 0 :=
    coordinate_ne_zero_of_reindexedLinearProjectivePointOver_mem_chart e (v i) (hV i) (c i) (hu i)
  refine ⟨hn, ?_⟩
  have hEvalRatio (i : Fin n) (j : Fin (N+1)) :
      ψ ((g i).appLE _ V (hv i) (homogeneousFormChartRatio (c i) (projectiveCoordinatePower d j))) =
        (v i (e j))^d / (v i (e (c i)))^d := by
    let x := homogeneousFormChartRatio (k := k) (c i) (projectiveCoordinatePower d j)
    change (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (((g i).appLE _ V (hv i) ≫ q.appLE V ⊤ hU) x) = _
    rw [Scheme.Hom.appLE_comp_appLE]
    have hcomp (q₁ q₂ : Spec (CommRingCat.of L) ⟶ _) (h : q₁ = q₂)
        (h₁ : ⊤ ≤ q₁ ⁻¹ᵁ standardFormChart (k := k) (c i))
        (h₂ : ⊤ ≤ q₂ ⁻¹ᵁ standardFormChart (k := k) (c i)) :
        q₁.appLE _ ⊤ h₁ x = q₂.appLE _ ⊤ h₂ x := by
      subst q₂
      rfl
    rw [hcomp _ _ (hg i) (hq i) (hu i)]
    unfold x
    rw [appLE_reindexedLinearProjectivePointOver_coordinatePower e (v i) (hV i) (c i) j (hn i) d (hu i)]
    exact ConcreteCategory.congr_hom (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of L))) _
  intro a
  rw [← he (C a), hC a, map_mul, map_prod, map_pow, he]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => hEvalRatio i (a i)


set_option backward.isDefEq.respectTransparency false in
/-- A projective ratio pulled back to the full product box evaluates to
the quotient of the two coordinates of the factor point. -/
theorem affineChartFieldPoint_eval_projectiveRatio
    {W : Y.Opens} (hW : IsAffineOpen W) (f : Γ(Y,W) →+* L)
    {N : ℕ} (g : Y ⟶ Proj (homogeneousSubmodule k (Fin (N+1) → k)))
    {σ : Type u} (e : Fin (N+1) ≃ σ) (c j : Fin (N+1))
    (h : W ≤ g ⁻¹ᵁ standardFormChart (k := k) c) (d : ℕ)
    (v : σ → L) (hv : v ≠ 0)
    (hg : affineChartFieldPoint hW f ≫ g =
      polynomialProjectivePointOver (k := k) v hv ≫ polynomialProjToFinLinear (k := k) e) :
    v (e c) ≠ 0 ∧
      f (g.appLE _ _ h (homogeneousFormChartRatio c (projectiveCoordinatePower d j))) =
        v (e j)^d / v (e c)^d := by
  let q := affineChartFieldPoint hW f
  obtain ⟨hU,hEval⟩ := affineChartFieldPoint_eval hW f
  have hq : ⊤ ≤ (q ≫ g) ⁻¹ᵁ standardFormChart (k := k) c :=
    hU.trans ((Opens.map q.base).map (homOfLE h)).le
  have hu : ⊤ ≤ (polynomialProjectivePointOver (k := k) v hv ≫
      polynomialProjToFinLinear (k := k) e) ⁻¹ᵁ standardFormChart (k := k) c := hg ▸ hq
  have hn := coordinate_ne_zero_of_reindexedLinearProjectivePointOver_mem_chart e v hv c hu
  refine ⟨hn, ?_⟩
  let x := homogeneousFormChartRatio (k := k) c (projectiveCoordinatePower d j)
  rw [← hEval]
  change (Scheme.ΓSpecIso (CommRingCat.of L)).hom
    ((g.appLE _ _ h ≫ q.appLE W ⊤ hU) x) = _
  rw [Scheme.Hom.appLE_comp_appLE]
  have hcomp (q₁ q₂ : Spec (CommRingCat.of L) ⟶ _) (h : q₁ = q₂)
      (h₁ : ⊤ ≤ q₁ ⁻¹ᵁ standardFormChart (k := k) c)
      (h₂ : ⊤ ≤ q₂ ⁻¹ᵁ standardFormChart (k := k) c) :
      q₁.appLE _ ⊤ h₁ x = q₂.appLE _ ⊤ h₂ x := by
    subst q₂
    rfl
  rw [hcomp _ _ hg hq hu]
  unfold x
  rw [appLE_reindexedLinearProjectivePointOver_coordinatePower e v hv c j hn d hu]
  exact ConcreteCategory.congr_hom (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of L))) _

end GonalityDensity

#print axioms GonalityDensity.affineChartFieldPoint_clearedFrameValue

#print axioms GonalityDensity.affineChartFieldPoint_eval_projectiveRatio
