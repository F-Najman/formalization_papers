import DensityMordellLangUniformActualGenericLiteralAuxiliary
import DensityMordellLangProductNormalizationEvaluations
import DensityMordellLangFiniteDominantProjectiveChart

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Cube TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open MvPolynomial Finset Height HomogeneousLocalization
open scoped BigOperators

namespace GonalityDensity
universe u

variable {k α : Type u} [Field k] [NumberField k] [Fintype α]
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- Homogeneous compatibility and nonvanishing are unchanged on the selected
normalization charts of the same generic factors. -/
theorem literalAuxiliary_generic_normalization_transport
    {n : ℕ} (L : Fin n → Type u) [∀ i, Field (L i)] [∀ i, Algebra k (L i)]
    (a : ∀ i, α → L i) (ha : ∀ i, a i ≠ 0)
    (p : Fin n → ProjectiveSpectrum (homogeneousSubmodule α k))
    (hp : ∀ i, polynomialProjectivePointOver (k:=k) (a i) (ha i) (IsLocalRing.closedPoint (L i)) = p i)
    (b : ∀ i, L i) (hb : ∀ i, b i ≠ 0)
    (d₀ : Fin n → ℕ) (M : ∀ i, Fin (d₀ i+1) → α → k) (j : ∀ i, Fin (d₀ i+1))
    (hf : ∀ i, gradedPolynomialProjection (p i).asHomogeneousIdeal (M i)
      (normalizedProjectionDenominator (j i) 1) ≠ 0)
    [IsDomain (finFieldTensor k n (fun i ↦ CommAlgCat.of k (L i)))]
    {I : Type*} (A G : I → MvPolynomial (Σ _ : Fin n, α) k) (d e : Fin n → ℕ)
    (hA : ∀ f i, (A f).IsWeightedHomogeneous (fun q ↦ if q.1 = i then 1 else 0) (d i))
    (hG : ∀ f i, (G f).IsWeightedHomogeneous (fun q ↦ if q.1 = i then 1 else 0) (e i)) :
    let K (i : Fin n) := CommAlgCat.of k (L i)
    let T (i : Fin n) := normalizationChartAlgebra (p i) (M i) (j i)
    let x (q : Σ _ : Fin n, α) := finFieldTensorInclude k n K q.1 (a q.1 q.2 / b q.1)
    let y (q : Σ _ : Fin n, α) := finFieldTensorInclude k n T q.1
      (normalizationOriginalCoord (p q.1) (M q.1) (j q.1) q.2)
    (∃ f, aeval x (A f) ≠ 0) → (∀ f g, aeval x (A f * G g - A g * G f) = 0) →
      IsDomain (finFieldTensor k n T) ∧ (∃ f, aeval y (A f) ≠ 0) ∧
        ∀ f g, aeval y (A f * G g - A g * G f) = 0 := by
  intro K T x y hne hCross
  have he (f g : I) : aeval x (A f) * aeval x (G g) = aeval x (A g) * aeval x (G f) := by
    simpa only [map_sub,map_mul,sub_eq_zero] using hCross f g
  obtain ⟨hn,hc⟩ := finChartTensor_numerator_frame_transport K T (fun i l => a i l / b i)
    (fun i => normalizationOriginalCoord (p i) (M i) (j i))
    (fun i R {_} hR => normalizationChart_standardRatio_zero_iff (a i) (ha i) (p i) (hp i)
      (M i) (j i) (hf i) (b i) (hb i) R hR) A G d e hA hG hne he
  refine ⟨isDomain_normalizationChart_product L a ha p hp d₀ M j hf,hn,?_⟩
  intro f g
  simpa only [map_sub,map_mul,sub_eq_zero] using hc f g

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of original coordinates on a normalization chart divides the
chosen point coordinates by the selected linear form. -/
theorem normalizationChart_point_original_scale
    (p : ProjectiveSpectrum (homogeneousSubmodule α k)) {d : ℕ}
    (M : Fin (d+1) → α → k) (j : Fin (d+1))
    (ev : MvPolynomial α k ⧸ p.asHomogeneousIdeal.toIdeal →+* k)
    (hconst : ∀ a : k, ev (gradedPolynomialProjection p.asHomogeneousIdeal M (C a)) = a)
    (hu : IsUnit (ev (gradedPolynomialProjection p.asHomogeneousIdeal M (normalizedProjectionDenominator j 1)))) :
    let g := gradedPolynomialProjection p.asHomogeneousIdeal M
    let φ := projectionChartPointAlgHom g j 1 one_ne_zero ev hconst hu
    ∀ l, φ (normalizationOriginalCoord p M j l) =
      (ev (g (normalizedProjectionDenominator j 1)))⁻¹ * ev (Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal (X l)) := by
  intro g φ l
  let x := Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal (X l)
  have hx : x ∈ p.asHomogeneousIdeal.quotientGrading 1 :=
    Submodule.mem_map.mpr ⟨X l, isHomogeneous_X _ _, rfl⟩
  change Away.lift _ ev hu (projectionChartReadCone g j 1 x) = _
  rw [projectionChartReadCone_eval_degree_one g j 1 ev hu x hx, div_eq_mul_inv, mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- The specified product chart map evaluates each original degree-one
coordinate as the ratio by the selected standard coordinate. -/
theorem literalStandardChart_point_scale {L : Type u} [Field L] [Algebra k L]
    {J : AbelianVariety k} (D : AbelianProjectiveHeightData J)
    {n N : ℕ} (X : Fin (n+1) → Over B) (e : ∀ i, X i ⟶ J.toOver)
    (idx : Fin (N+2) ≃ D.index) (c : Fin (n+1) → Fin (N+2))
    (U : ∀ i, (X i).left.Opens)
    (hU : ∀ i, U i = ((e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx)
      ⁻¹ᵁ standardFormChart (k := k) (c i))
    (q₀ : Over.mk (Spec.algebraMap k L) ⟶ ∏ᶜ X)
    (a : Fin (n+1) → D.index → L) (ha : ∀ i, a i ≠ 0)
    (hrep : ∀ i, (q₀ ≫ Pi.π X i ≫ e i).left ≫ D.embedding =
      polynomialProjectivePointOver (k:=k) (a i) (ha i)) :
    let W := finProductAffineBox (n+1) X U
    ∀ (χ : Sec (∏ᶜ X).hom W →ₐ[k] L) (hW : IsAffineOpen W),
      affineChartFieldPoint hW χ.toRingHom = q₀.left →
    let x (i : Fin (n+1)) := (e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx
    let V (i : Fin (n+1)) (h : D.index) : Sec (∏ᶜ X).hom W :=
      pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i)) (finProductAffineBox_le X U i)
        ((x i).appLE _ _ ((hU i).le) (homogeneousFormChartRatio (c i)
          (projectiveCoordinatePower 1 (idx.symm h))))
    (∀ i, a i (idx (c i)) ≠ 0) ∧
      ∀ i l, χ (V i l) = (a i (idx (c i)))⁻¹ * a i l := by
  intro W χ hW hχ x V
  have hf (i : Fin (n+1)) :
      affineChartFieldPoint hW χ.toRingHom ≫ (Pi.π X i).left ≫ x i =
        polynomialProjectivePointOver (k := k) (a i) (ha i) ≫
          polynomialProjToFinLinear (k := k) idx := by
    rw [hχ,← hrep i]
    simp only [Over.comp_left, x, Category.assoc]
  have hU' (i : Fin (n+1)) :
      W ≤ ((Pi.π X i).left ≫ x i) ⁻¹ᵁ standardFormChart (k := k) (c i) := by
    rw [Scheme.Hom.comp_preimage, ← hU i]
    exact finProductAffineBox_le X U i
  have hh (i : Fin (n+1)) (j : Fin (N+2)) := affineChartFieldPoint_eval_projectiveRatio
    hW χ.toRingHom ((Pi.π X i).left ≫ x i) idx (c i) j (hU' i) 1 (a i) (ha i) (hf i)
  refine ⟨fun i => (hh i (c i)).1,?_⟩
  intro i l
  let j := idx.symm l
  have hcomp := Scheme.Hom.appLE_comp_appLE (Pi.π X i).left (x i) _ (U i) W (hU i).le
    (finProductAffineBox_le X U i)
  have he := (hh i j).2
  rw [← hcomp, pow_one, pow_one, div_eq_mul_inv, idx.apply_symm_apply] at he
  exact he.trans (mul_comm _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Factorwise rescaling compares the two affine evaluations of the
same multihomogeneous frame at the chosen point. -/
theorem literalAuxiliary_rational_normalization_transport
    {n : ℕ} {I : Type*} [Finite I]
    (T : Fin n → CommAlgCat.{u} k) (φ : ∀ i, T i →ₐ[k] k)
    (u : ∀ i, α → T i) (a x : Fin n → α → k) (t s : Fin n → k)
    (ht : ∀ i, t i ≠ 0) (hs : ∀ i, s i ≠ 0)
    (ha : ∀ i l, φ i (u i l) = t i * a i l) (hx : ∀ i l, x i l = s i * a i l)
    (G : I → MvPolynomial (Σ _ : Fin n, α) k) (e : Fin n → ℕ)
    (hG : ∀ f i, (G f).IsWeightedHomogeneous (fun q ↦ if q.1 = i then 1 else 0) (e i)) :
    let v (f : I) := aeval (fun q : Σ _ : Fin n, α ↦ x q.1 q.2) (G f)
    let w (f : I) := finChartTensorLift n T φ
      (aeval (fun q : Σ _ : Fin n, α ↦ finFieldTensorInclude k n T q.1 (u q.1 q.2)) (G f))
    (∃ f, v f ≠ 0) → (∃ f, w f ≠ 0) ∧ logHeight w = logHeight v := by
  intro v w hne
  let c := ∏ i, (s i)^e i
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hs i)
  let a' (f : I) := aeval (fun q : Σ _ : Fin n, α ↦ a q.1 q.2) (G f)
  have hv (f : I) : v f = c * a' f := by
    change aeval (fun q : Σ _ : Fin n, α ↦ x q.1 q.2) (G f) = _
    simp_rw [hx]
    exact aeval_sigmaBlock_scale a s (G f) e ((sigmaBlockDegree_iff_weightedHomogeneous _ _).mpr (hG f))
  have he := finChartTensor_specialized_frame_height T φ u a t ht ha G e hG
  refine ⟨he.2.2.mpr ?_,he.2.1.trans ?_⟩
  · obtain ⟨f,hf⟩ := hne
    exact ⟨f,fun hz => hf ((hv f).trans (mul_eq_zero.mpr (Or.inr hz)))⟩
  · have hh : v = c • a' := funext hv
    exact (hh ▸ Height.logHeight_smul_eq_logHeight a' hc).symm

end GonalityDensity

#print axioms GonalityDensity.literalAuxiliary_generic_normalization_transport
#print axioms GonalityDensity.normalizationChart_point_original_scale
#print axioms GonalityDensity.literalStandardChart_point_scale
#print axioms GonalityDensity.literalAuxiliary_rational_normalization_transport
