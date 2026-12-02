import DensityMordellLangLiteralNormalizationTransport

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Cube AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Finset Matrix Height Height.AdmissibleAbsValues MvPolynomial
open scoped BigOperators MonObj

namespace GonalityDensity
noncomputable section
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The selected projective component tuple has a literal bounded auxiliary
numerator and frame on a common prescribed degree ray. -/
theorem exists_uniform_literalAuxiliary_onNormalizationCharts (D : AbelianProjectiveHeightData J) [Fintype D.index]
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
      ∀ (q₀ : Over.mk (Spec.algebraMap k k) ⟶ ∏ᶜ X)
        (aPoint : Fin (n+1) → D.index → k) (haPoint : ∀ i, aPoint i ≠ 0),
      (∀ i, (q₀ ≫ Pi.π X i ≫ e i).left ≫ D.embedding =
        polynomialProjectivePointOver (k:=k) (aPoint i) (haPoint i)) →
      ∀ (d₀ : Fin (n+1) → ℕ) (M : ∀ i, Fin (d₀ i+1) → D.index → k)
        (j : ∀ i, Fin (d₀ i+1)),
      (∀ i, gradedPolynomialProjection (p i).asHomogeneousIdeal (M i)
        (normalizedProjectionDenominator (j i) 1) ≠ 0) →
      let T (i : Fin (n+1)) := normalizationChartAlgebra (p i) (M i) (j i)
      let orig (i : Fin (n+1)) := normalizationOriginalCoord (p i) (M i) (j i)
      ∀ (φ : ∀ i, T i →ₐ[k] k) (t₀ : Fin (n+1) → k), (∀ i, t₀ i ≠ 0) →
      (∀ i l, φ i (orig i l) = t₀ i * aPoint i l) →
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
        Height.logHeight (fun f => pt (aeval V (B' f))) =
          Height.logHeight (fun f => aeval (fun q : Xvars => aPoint q.1 q.2) (B' f)) ∧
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
  obtain ⟨m,d,hd,C,hC,hε,Q,hLaw,hAux⟩ :=
    exists_uniform_actualLiteralAuxiliary_onGenericComponents D κ₀ r₀ D₀ hn dimensions hDimPos β hβ idx
  refine ⟨m,d,hd,C,hC,hε,Q,hLaw,?_⟩
  intro X _ _ e he hG hDim hCap hFinite F₀ hF hR
  dsimp only
  intro hPrime hPD q₀ aPoint haPoint hRep d₀ M j hf φ t₀ ht₀ hφ
  obtain ⟨c,hAff,hU,hq,L,fields,scalars,ρ,hL,hIn,hDomain,a,ha,hApt,hBase,hRat,hA⟩ :=
    hAux X e hG hDim hCap hFinite F₀ hF hR hPrime hPD k q₀
  letI := fields
  letI := scalars
  letI := hDomain
  let p (i : Fin (n+1)) := (((e i).left ≫ D.embedding) (genericPoint (X i).left))
  have hNormDomain := isDomain_normalizationChart_product L a ha p hApt d₀ M j hf
  refine ⟨hNormDomain,?_⟩
  intro r multiple minimum hmultiple
  obtain ⟨S,t,hS,hMul,hMin,ht,ht',Bdegree,A,B',χ,⟨hW,hχ⟩,hBNe,hANe,hCross,hOne,hADeg,hBDeg,hBcap,hLaw',hCoeff⟩ :=
    hA r multiple minimum hmultiple
  have hScale := literalStandardChart_point_scale D X e idx c _ hU q₀ aPoint haPoint hRep χ hW hχ
  obtain ⟨hden,hScl⟩ := hScale
  let T (i : Fin (n+1)) := normalizationChartAlgebra (p i) (M i) (j i)
  let orig (i : Fin (n+1)) := normalizationOriginalCoord (p i) (M i) (j i)
  obtain ⟨hNonzeroFrame,_⟩ := literalAuxiliary_rational_normalization_transport T φ orig aPoint _
    t₀ (fun i => (aPoint i (idx (c i)))⁻¹) ht₀
    (fun i => inv_ne_zero (hden i)) hφ hScl B' Bdegree hBDeg hBNe
  have hHeight := (finChartTensor_specialized_frame_height T φ orig aPoint t₀ ht₀ hφ B' Bdegree hBDeg).2.1
  dsimp only at hANe hCross
  simp_rw [hRat] at hANe hCross
  obtain ⟨_,hNonzeroNumerator,hCross'⟩ := literalAuxiliary_generic_normalization_transport L a ha p hApt
    (fun i => a i (idx (c i))) hBase d₀ M j hf A B' _ Bdegree hADeg hBDeg hANe hCross
  refine ⟨S,t,hS,hMul,hMin,ht,ht',Bdegree,A,B',hNonzeroFrame,hHeight,hNonzeroNumerator,hCross',
    hOne,hADeg,hBDeg,hBcap,hLaw',?_⟩
  let Supports := Σ f : Fin n → Fin (N+2), (A f).support
  exact (Height.logHeight_le_logHeightAff _).trans
    (hCoeff (fun h : Supports => h.1) (fun h : Supports => h.2.1))

end
end GonalityDensity

#print axioms GonalityDensity.exists_uniform_literalAuxiliary_onNormalizationCharts
