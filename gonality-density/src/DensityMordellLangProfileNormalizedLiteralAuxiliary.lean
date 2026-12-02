import DensityMordellLangUniformSelectedChartLiteralAuxiliary
import DensityMordellLangSelectOriginalProjectionChart

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open CartesianMonoidalCategory
open AlgebraicGeometry.Cube AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Finset Matrix Height Height.AdmissibleAbsValues MvPolynomial
open scoped BigOperators MonObj

set_option Elab.async false
set_option cleanup.letToHave false

namespace GonalityDensity
noncomputable section
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- The selected projective component tuple has a literal bounded auxiliary
numerator and frame on a common prescribed degree ray. -/
theorem exists_profileLiteralAuxiliary_onNormalizationCharts (D : AbelianProjectiveHeightData J) [Fintype D.index]
    {n N : ℕ} (κ₀ : Fin (n+1) → Type u) [∀ i, Fintype (κ₀ i)] (r₀ D₀ : Fin (n+1) → ℕ) 
    (hn : 0 < n) (dimensions : Fin (n+1) → ℕ) (hDimPos : 0 < ∑ i, dimensions i)
    (β : Fin (n+1) → ℝ) (hβ : ∀ i, 0 ≤ β i) (idx : Fin (N+2) ≃ D.index) :
    let a := ∑ i, dimensions i
    let T := (2:ℝ)^a * ∏ i, β i
    let ε := min 1 (1/(4*(a.factorial:ℝ)*((a:ℝ)*T*2^(a-1)+1)))
    ∃ m d : ℕ, 0 < d ∧ ∃ C ≥ 0, 0 < ε ∧
      ∃ (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
        MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k),
      DyadicFrameTensorEvaluation D m d Q ∧
      ∀ (X : Fin (n+1) → Over B) [IsIntegral (∏ᶜ X).left] [∀ i, IsIntegral (X i).left]
    (e : ∀ i, X i ⟶ J.toOver) [∀ i, IsClosedImmersion (e i).left]
    (hG : ∀ i, GeometricallyIntegral (X i).hom)
    (hDim : ∀ i, topologicalKrullDim (X i).left = (dimensions i : WithBot ℕ∞))
    (hCap : ∀ i, HasFactorEulerDegreeBound (X i)
      (LineBundleClass.pullback (e i).left (LineBundleClass.pullback D.embedding
        (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1)))) (dimensions i) (β i))
    (hFinite : let f := (weightedAbelianDifference e (fun _ => 1)).left
      ∃ V : f.image.Opens, (V : Set f.image).Nonempty ∧ IsFinite (f.toImage ∣_ V) ∧ Surjective (f.toImage ∣_ V)),
    ∀ F₀ : ∀ i, κ₀ i → MvPolynomial D.index k,
      (∀ i j, ∃ d' ≤ D₀ i, (F₀ i j).IsHomogeneous d') →
      (∀ i, ringKrullDim (MvPolynomial D.index k ⧸ Ideal.span (Set.range (F₀ i))) = r₀ i) →
      let g (i : Fin (n+1)) := (e i).left ≫ D.embedding
      let p (i : Fin (n+1)) := (g i) (genericPoint (X i).left)
      (∀ i, Ideal.span (Set.range (F₀ i)) ≤ (p i).asHomogeneousIdeal.toIdeal) →
      (∀ i, ringKrullDim (MvPolynomial D.index k ⧸ (p i).asHomogeneousIdeal.toIdeal) = r₀ i) →
      ∀ (q : 𝟙_ (Over B) ⟶ ∏ᶜ X),
      let x (i : Fin (n+1)) : Additive (𝟙_ (Over B) ⟶ J.toOver) := Additive.ofMul (q ≫ Pi.π X i ≫ e i)
      let y (i : Fin (n+1)) : D.index → k := D.coordinates (x i)
      ∀ (d₀ : Fin (n+1) → ℕ) (M : ∀ i, Fin (d₀ i+1) → D.index → k)
        (j : ∀ i, Fin (d₀ i+1)),
      let T (i : Fin (n+1)) := normalizationChartAlgebra (p i) (M i) (j i)
      let orig (i : Fin (n+1)) := normalizationOriginalCoord (p i) (M i) (j i)
      ∀ (hy : ∀ i, ∀ T ∈ (p i).asHomogeneousIdeal.toIdeal, eval (y i) T = 0),
      let χ i := coneRationalEvaluation (p i).asHomogeneousIdeal.toIdeal (y i) (hy i)
      let pr i := gradedPolynomialProjection (p i).asHomogeneousIdeal (M i)
      ∀ (hnz : ∀ i, IsUnit (χ i (pr i (normalizedProjectionDenominator (j i) 1)))),
      let hconst (i : Fin (n+1)) (a : k) : χ i (pr i (MvPolynomial.C a)) = a := by
        change χ i ((Ideal.Quotient.mkₐ k (p i).asHomogeneousIdeal.toIdeal)
          (projectionPullback (M i) (MvPolynomial.C a))) = a
        simp [projectionPullback, ← MvPolynomial.algebraMap_eq]
      let φ (i : Fin (n+1)) : T i →ₐ[k] k :=
        projectionChartPointAlgHom (pr i) (j i) 1 one_ne_zero (χ i).toRingHom (hconst i) (hnz i)
      IsDomain (finFieldTensor k (n+1) T) ∧
      ∀ (r : Fin (n+1) → ℕ) (multiple minimum : ℕ), 0 < multiple →
      let w (i : Fin (n+1)) := 2^r i
      let Xvars := Σ _ : Fin (n+1), D.index
      let I := Fin n → Fin (N+2)
      let V (h : Xvars) := finFieldTensorInclude k (n+1) T h.1 (orig h.1 h.2)
      let pt := finChartTensorLift (n+1) T φ
      ∃ S t : ℕ, 0 < S ∧ multiple ∣ S ∧ minimum ≤ S ∧ ε/2*(S:ℝ) ≤ t ∧ t ≤ S ∧
        ∃ (Bdegree : Fin (n+1) → ℕ) (A B' : I → MvPolynomial Xvars k),
        (∃ f, pt (aeval V (B' f)) ≠ 0) ∧
        (∃ f, aeval (fun q : Xvars => y q.1 q.2) (B' f) ≠ 0) ∧
        Height.logHeight (fun f => pt (aeval V (B' f))) =
          Height.logHeight (fun f => aeval (fun q : Xvars => y q.1 q.2) (B' f)) ∧
        (∃ f, aeval V (A f) ≠ 0) ∧
        (∀ f g', aeval V (A f * B' g' - A g' * B' f) = 0) ∧
        (∃ f v, v ∈ (A f).support ∧ (A f).coeff v = 1) ∧
        (∀ f i, (A f).IsWeightedHomogeneous (fun q : Xvars => if q.1 = i then 1 else 0)
          (weightedAuxiliaryMultidegree w S t i)) ∧
        (∀ f i, (B' f).IsWeightedHomogeneous (fun q : Xvars => if q.1 = i then 1 else 0) (Bdegree i)) ∧
        (∀ i, Bdegree i ≤ 4*(m+1)*S*(w i)^2) ∧
        (∃ (p : ℕ) (chart : Fin n → D.index × D.index × D.index), S = d*p ∧
          ∀ f, B' f = literalDyadicFrameSigma
            (fun i x => Q (r i.succ) (r i.castSucc) true (chart i) (fun _ => x)) p
            (fun i => idx (f i))) ∧
        Height.logHeight (fun h : Σ f : I, (A f).support => (A h.1).coeff h.2) ≤
            C*(S:ℝ)*∑ i, (w i:ℝ)^2*(1+∑ j, (F₀ i j).logHeight) := by
  classical
  intro a T ε
  obtain ⟨fm,fd,hfd,L,hL,hε,Q,hLaw,hAux⟩ :=
    exists_uniform_literalAuxiliary_onNormalizationCharts D κ₀ r₀ D₀ hn dimensions hDimPos β hβ idx
  refine ⟨fm,fd,hfd,L,hL,hε,Q,hLaw,?_⟩
  intro X _ _ e _ hG hDim hCap hFin F hF hR g p hFP hPD q x y ν M j R orig hy χ pr hnz cst φ
  let z (i : Fin (n+1)) := (χ i (pr i (normalizedProjectionDenominator (j i) 1)))⁻¹
  have hz (i : Fin (n+1)) : z i ≠ 0 := inv_ne_zero (hnz i).ne_zero
  have hpiv (i : Fin (n+1)) : pr i (normalizedProjectionDenominator (j i) 1) ≠ 0 := fun h =>
    (hnz i).ne_zero (by rw [h,map_zero])
  have hzφ (i : Fin (n+1)) (l : D.index) : φ i (orig i l) = z i*y i l := by
    have hh := normalizationChart_point_original_scale (p i) (M i) (j i)
      (χ i).toRingHom (cst i) (hnz i) l
    refine hh.trans ?_
    change z i * coneRationalEvaluation (p i).asHomogeneousIdeal.toIdeal (y i) (hy i)
      (Ideal.Quotient.mk (p i).asHomogeneousIdeal.toIdeal (MvPolynomial.X l)) = z i*y i l
    rw [coneRationalEvaluation_X]
  have hid : Spec.algebraMap k k = 𝟙 B := by
    simp only [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let q₀ : Over.mk (Spec.algebraMap k k) ⟶ ∏ᶜ X :=
    Over.homMk q.left ((Over.w q).trans hid.symm)
  have hq₀ : q₀.left = q.left := rfl
  have hRep (i : Fin (n+1)) : (q₀ ≫ Pi.π X i ≫ e i).left ≫ D.embedding =
      polynomialProjectivePointOver (k:=k) (y i) (D.coordinates_nonzero (x i)) := by
    simp only [Over.comp_left,hq₀]
    rw [polynomialProjectivePointOver_self,D.representsPoint]
    rfl
  obtain ⟨hDom,h⟩ := hAux X e hG hDim hCap hFin F hF hR hFP hPD q₀ y
    (fun i => D.coordinates_nonzero (x i)) hRep ν M j hpiv φ z hz hzφ
  refine ⟨hDom,?_⟩
  intro r mul min hmul
  obtain ⟨S,t,hS,hMul,hMin,ht,htS,dFr,A,Fm,hFm,hFrame,hA,hCross,hOne,hAd,hFd,hDb,hFormula,hCoeff⟩ :=
    h r mul min hmul
  have hn : ∃ f : Fin n → Fin (N+2), aeval (fun q : Σ _ : Fin (n+1), D.index => y q.1 q.2) (Fm f) ≠ 0 :=
    (finChartTensor_specialized_frame_height R φ orig y z hz hzφ Fm dFr hFd).2.2.mp hFm
  exact ⟨S,t,hS,hMul,hMin,ht,htS,dFr,A,Fm,hFm,hn,hFrame,hA,hCross,hOne,hAd,hFd,hDb,hFormula,hCoeff⟩

end
end GonalityDensity

#print axioms GonalityDensity.exists_profileLiteralAuxiliary_onNormalizationCharts
