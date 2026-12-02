import DensityMordellLangProfileNormalizedLiteralAuxiliary
import DensityMordellLangLiteralForwardFrameBound
import DensityMordellLangSelectedLiteralFrameCut
import DensityMordellLangSelectedGoodChartFamilyInputs

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open CartesianMonoidalCategory
open AlgebraicGeometry.Cube AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Finset Matrix Height Height.AdmissibleAbsValues MvPolynomial
open scoped BigOperators MonObj

set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 3000

namespace GonalityDensity
noncomputable section
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 35000 in
/-- The selected normalized charts give the actual literal frame height or a
bounded proper cut at the original point of one factor. -/
theorem exists_uniform_literalAuxiliary_selectedHeightOrCut (D : AbelianProjectiveHeightData J) [Fintype D.index] [DecidableEq D.index] [Nonempty D.index]
    {n N : ℕ} (κ₀ : Fin (n+1) → Type u) [∀ i, Fintype (κ₀ i)] (r₀ D₀ : Fin (n+1) → ℕ) 
    (hn : 0 < n) (dimensions : Fin (n+1) → ℕ) (hDimPos : 0 < ∑ i, dimensions i)
    (ν dP Bframe : Fin (n+1) → ℕ) (Cjet : Fin (n+1) → ℝ) (hCjet : ∀ i, 0 ≤ Cjet i)
    (β : Fin (n+1) → ℝ) (hβ : ∀ i, 0 ≤ β i) (idx : Fin (N+2) ≃ D.index) :
    let a := ∑ i, dimensions i
    let T := (2:ℝ)^a * ∏ i, β i
    let ε := min 1 (1/(4*(a.factorial:ℝ)*((a:ℝ)*T*2^(a-1)+1)))
    ∃ K : ℝ, 0 < K ∧ ∃ gap : ℕ, 1 ≤ gap ∧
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
      let g (i : Fin (n+1)) : (X i).left ⟶ Proj (homogeneousSubmodule D.index k) := (e i).left ≫ D.embedding
      let p (i : Fin (n+1)) : ProjectiveSpectrum (homogeneousSubmodule D.index k) := (g i) (genericPoint (X i).left)
      (∀ i, Ideal.span (Set.range (F₀ i)) ≤ (p i).asHomogeneousIdeal.toIdeal) →
      (∀ i, ringKrullDim (MvPolynomial D.index k ⧸ (p i).asHomogeneousIdeal.toIdeal) = r₀ i) →
      ∀ (q : 𝟙_ (Over B) ⟶ ∏ᶜ X),
      let x (i : Fin (n+1)) : Additive (𝟙_ (Over B) ⟶ J.toOver) := Additive.ofMul (q ≫ Pi.π X i ≫ e i)
      let y (i : Fin (n+1)) : D.index → k := D.coordinates (x i)
      ∀ (hy : ∀ i, ∀ T ∈ (p i).asHomogeneousIdeal.toIdeal, eval (y i) T = 0),
      (∀ i, SelectedFactorGood (n := ν i) (F₀ i) (p i).asHomogeneousIdeal (y i) (hy i)
        (∑ l, (F₀ i l).logHeight) (dP i) (Bframe i) (Cjet i)) →
      ∀ (r : Fin (n+1) → ℕ),
      let w (i : Fin (n+1)) : ℕ := 2^r i
      (∀ i : Fin n, (gap : ℝ) ≤ (w i.castSucc : ℝ)/w i.succ) →
      let H : ℝ := ∑ i, (w i : ℝ)^2*(1+∑ l, (F₀ i l).logHeight)
      let Δ : ℝ := rationalAbelianProductHeight D.pointHeight (q ≫ weightedAbelianDifference e w)
      (∃ i, (w i : ℝ)^2*D.pointHeight (x i).toMul ≤ (2/(ε/2))*Δ + K*H) ∨
      (∃ (i : Fin (n+1)) (T : MvPolynomial D.index k), T.IsHomogeneous T.totalDegree ∧
        T ∉ (p i).asHomogeneousIdeal.toIdeal ∧ aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
        (T.totalDegree : ℝ) ≤ K ∧ (w i : ℝ)^2*T.logHeight ≤ K*H) := by
  classical
  intro a T ε
  obtain ⟨fm,fd,hfd,L,hL,hε,Q,hLaw,hAux⟩ :=
    exists_profileLiteralAuxiliary_onNormalizationCharts D κ₀ r₀ D₀ hn dimensions hDimPos β hβ idx
  let chartVars : Fin (n+1) → Type u := fun i => ULift.{u} (Fin (Fintype.card D.index - (ν i+1)))
  let sp : Fin (n+1) → ℕ := fun i => 2^((ν i+1)*dP i)
  let cB := univ.sup Bframe
  let cD := univ.sup D₀
  let frameLoss : ℝ := 5 * ((totalWeight k : ℝ) *
    (Fintype.card (Σ i, chartVars i ⊕ Fin (ν i)) + Fintype.card (Σ i, Fin (ν i)) + 1) * Real.log 2)
  obtain ⟨U,V,Jr,E,Cj,hU,hV,hJr,hE,hCj,hRad,hExp,hCj',hBasis⟩ :=
    exists_uniform_selected_chart_numeric_bounds (k := k) (α := fun _ => D.index) (σ := chartVars)
      ν Bframe dP sp Cjet hCjet
  have hLoss : 0 ≤ concreteChartUniformLoss frameLoss L V U Jr E Cj := by
    dsimp only [concreteChartUniformLoss,frameLoss]
    positivity
  obtain ⟨θ,hθ,hθ₁,hθK⟩ := exists_concreteChart_index hLoss (show 0 < ε/2 by positivity)
  let W := 6*D.comparisonBound + (n:ℝ)*(2*D.comparisonBound)
  obtain ⟨K,hK,gap,hGap,hAlt⟩ := exists_selectedOriginalChartFrame_point_or_literal_cut
    (k := k) ν (fun _ => D.index) chartVars κ₀ (Fintype.equivFin _).symm cB cD hn
    θ (ε/2) L V U Jr E Cj W hθ hθ₁ (by positivity)
    hL hV hU hJr hE hCj hθK
  refine ⟨K,hK,gap,hGap,?_⟩
  as_aux_lemma =>
    intro X _ _ e _ hG hDim hCap hFin F hF hR g p hFP hPD q x y hy hGood r w hgap H Δ
    let I (i : Fin (n+1)) := (p i).asHomogeneousIdeal
    letI : ∀ i, (I i).toIdeal.IsPrime := fun i => (p i).isPrime
    obtain ⟨M,j,b,hM,hb,hb₀,hbs,hCenter,hprojF,hprojI,hχ,hnz,hDom,
      P,τ,v,hDP,hSP,hP,hDer,hv,hEt,hτ₀,hτX,hJet⟩ :=
        exists_selectedGoodChart_family_inputs ν I F y hy dP Bframe Cjet hGood
    let proj (i : Fin (n+1)) := gradedPolynomialProjection (I i) (fun u l => (M i u l : k))
    let χ (i : Fin (n+1)) := coneRationalEvaluation (I i).toIdeal (y i) (hy i)
    let cst (i : Fin (n+1)) (z : k) : χ i (proj i (MvPolynomial.C z)) = z := by
      change χ i ((Ideal.Quotient.mkₐ k (I i).toIdeal)
        (projectionPullback (fun j l => (M i j l : k)) (MvPolynomial.C z))) = z
      simp [projectionPullback, ← MvPolynomial.algebraMap_eq]
    let R (i : Fin (n+1)) := normalizationChartAlgebra (p i) (fun u l => (M i u l : k)) (j i)
    let φ (i : Fin (n+1)) : R i →ₐ[k] k :=
      projectionChartPointAlgHom (proj i) (j i) 1 one_ne_zero (χ i).toRingHom (cst i) (hnz i)
    obtain ⟨_, hLiter⟩ := hAux X e hG hDim hCap hFin F hF hR hFP hPD q ν
      (fun i u l => (M i u l : k)) j hy hnz
    obtain ⟨S,t,hS,_,_,ht,htS,dFr,A,Fm,hFm,hFrNZ,hFrame,hA,hCross,hOne,hAd,hFd,hDb,⟨power,branch,hRay,hFormula⟩,hCoeff⟩ :=
      hLiter r 1 1 (by decide)
    let vec (q : Σ _ : Fin (n+1), D.index) := finFieldTensorInclude k (n+1) R q.1
      (normalizationOriginalCoord (p q.1) (fun u l => (M q.1 u l : k)) (j q.1) q.2)
    let point := finChartTensorLift (n+1) R φ
    let ht' (i : Fin (n+1)) := Height.logHeight (y i)
    let cost i := 1+∑ l, (F i l).logHeight
    have hCost (i : Fin (n+1)) : 1 ≤ cost i :=
      le_add_of_nonneg_right (sum_nonneg fun l _ => MvPolynomial.logHeight_nonneg _)
    have hFr' : (S:ℝ)*(2*(∑ i : Fin n, ((w i.castSucc:ℝ)^2*ht' i.castSucc +
        (w i.succ:ℝ)^2*ht' i.succ)) - Δ - W*H) ≤
        Height.logHeight (fun f => point (aeval vec (Fm f))) := by
      rw [show Height.logHeight (fun f => point (aeval vec (Fm f))) =
        Height.logHeight (fun f => aeval (fun q : Σ _ : Fin (n+1), D.index => y q.1 q.2) (Fm f)) from hFrame,
        hRay]
      exact literalDyadicFrame_forward_height_lower D fm fd Q hLaw idx e q r power branch Fm hFormula cost hCost hFrNZ
    have hc : ∀ i, _ := fun i => logHeightAff_selected_chart_center_le (I i)
      (fun u l => (M i u l : k)) (j i) (b i) (hb₀ i) (hbs i) (y i) (hy i) U
        (hBasis b hb i).1 (cst i) (hnz i)
    have hj : ∀ i, _ := fun i => (hJet i).trans (mul_le_mul_of_nonneg_right (hCj' i)
      (add_nonneg (Height.logHeight_nonneg _) (zero_le_one.trans (hCost i))))
    have hFrameCap (i : Fin (n+1)) (l : Fin (ν i+1)) (t : D.index) : M i l t ≤ cB :=
      (hM i l t).trans (Finset.le_sup (f := Bframe) (mem_univ i))
    have hBasisCap (i : Fin (n+1)) (l : Option (chartVars i ⊕ Fin (ν i))) (t : D.index) :
        ∃ c ≤ cB, b i l t = (c:k) := by
      obtain ⟨c,hc,h⟩ := hb i l t
      exact ⟨c,hc.trans (Finset.le_sup (f := Bframe) (mem_univ i)),h⟩
    have hDegreeCap (i : Fin (n+1)) (l : κ₀ i) : ∃ d ≤ cD, (F i l).IsHomogeneous d := by
      obtain ⟨d,hd,h⟩ := hF i l
      exact ⟨d,hd.trans (Finset.le_sup (f := D₀) (mem_univ i)),h⟩
    have hVan (i : Fin (n+1)) (l : κ₀ i) : F i l ∈ (I i).toIdeal :=
      hFP i (Ideal.subset_span (Set.mem_range_self l))
    let hAltGeom := @hAlt I (fun i => (p i).isPrime) M hFrameCap j b hBasisCap hb₀ hbs
      F hDegreeCap hVan hCenter y hy hprojF hprojI hχ hnz hDom
    let hAltJet := hAltGeom τ hτ₀ hτX P hP hDer v hv hEt dP sp hDP hSP
    let hAltRay := @hAltJet w (fun _ => pow_pos (by decide) _) hgap S t hS
      (htS.trans ((Nat.le_add_right S S).trans_eq (two_mul S).symm)) ht hc hj
      (Fin n → Fin (N+2)) (inferInstance : Finite (Fin n → Fin (N+2)))
    change (∃ i, (w i : ℝ)^2*Height.logHeight (y i) ≤ (2/(ε/2))*Δ + K*H) ∨ _
    exact hAltRay A Fm hAd hOne Δ (fun i => (hBasis b hb i).2) hRad hExp hCoeff hFr' hCross hA hFm

end
end GonalityDensity

#print axioms GonalityDensity.exists_uniform_literalAuxiliary_selectedHeightOrCut
