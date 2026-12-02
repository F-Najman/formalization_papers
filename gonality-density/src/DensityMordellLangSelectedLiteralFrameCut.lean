import DensityMordellLangSelectedOriginalChartFrameAlternative
import DensityMordellLangLiteralFrameIndexLift
import DensityMordellLangMultihomogeneousChartEvaluation

open MvPolynomial Finset Height AdmissibleAbsValues
namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k]
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The selected-chart alternative directly consumes a literal auxiliary
numerator and frame, including a frame index in the natural universe. -/
theorem exists_selectedOriginalChartFrame_point_or_literal_cut
    {m N : ℕ} (r : Fin (m+1) → ℕ) (σ γ ι : Fin (m+1) → Type u)
    [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)] [∀ i, DecidableEq (σ i)]
    [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    (index : Fin N ≃ (Σ i, Fin (r i)))
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (B D : ℕ)
    (hm : 0 < m)
    (θ ε L V U J₁ E₁ Cjet Wframe : ℝ)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hε : 0 < ε)
    (hL : 0 ≤ L) (hV : 0 ≤ V) (hU : 0 ≤ U) (hJ₁ : 0 ≤ J₁) (hE₁ : 0 ≤ E₁) (hCjet : 0 ≤ Cjet)
    (hθK : θ * concreteChartUniformLoss
      (5 * (totalWeight k * (Fintype.card (Σ i, γ i ⊕ Fin (r i)) +
        Fintype.card (Σ i, Fin (r i)) + 1) * Real.log 2)) L V U J₁ E₁ Cjet ≤ ε/2) :
    ∃ Bctl : ℝ, 0 < Bctl ∧ ∃ C : ℕ, 1 ≤ C ∧
    ∀ (I : ∀ i, HomogeneousIdeal (homogeneousSubmodule (σ i) k))
      [hPrime : ∀ i, (I i).toIdeal.IsPrime]
      (frame : ∀ i, Fin (r i+1) → σ i → ℕ), (∀ i l j, frame i l j ≤ B) →
    ∀ (j : ∀ i, Fin (r i+1))
      (b : ∀ i, Module.Basis (Option (γ i ⊕ Fin (r i))) k (σ i → k)),
    (∀ i l j, ∃ t : ℕ, t ≤ B ∧ b i l j = (t:k)) →
    (∀ i, b i none = fun l => (frame i (j i) l : k)) →
    (∀ i (t : Fin (r i)), b i (some (.inr t)) = fun l => (frame i ((j i).succAbove t) l : k)) →
    ∀ (F : ∀ i, ι i → MvPolynomial (σ i) k),
    (∀ i l, ∃ d ≤ D, (F i l).IsHomogeneous d) →
    (∀ i l, F i l ∈ (I i).toIdeal) →
    (∀ i, Ideal.span (Set.range (X : σ i → MvPolynomial (σ i) k)) ≤
      (Ideal.span (Set.range (F i) ∪ Set.range
        (projectionLinearForm (fun j l => (frame i j l : k))))).radical) →
    ∀ (y : ∀ i, σ i → k) (hy : ∀ i, ∀ f ∈ (I i).toIdeal, eval (y i) f = 0),
    let p i := (I i).toIdeal
    let proj i := gradedPolynomialProjection (I i) (fun u l => (frame i u l : k))
    (∀ i, (proj i).toRingHom.Finite) → (∀ i, Function.Injective (proj i)) →
    let χ i := coneRationalEvaluation (p i) (y i) (hy i)
    (∀ i, χ i (proj i (X (j i))) ≠ 0) →
    ∀ (hnz : ∀ i, IsUnit (χ i (proj i (normalizedProjectionDenominator (j i) 1)))),
    let rA i := projectionSourceChart (proj i) (j i) 1
    let ρ i := projectionChartCoordinateHom (proj i) (j i) 1 one_ne_zero
    letI : ∀ i, Algebra (MvPolynomial (Fin (r i)) k) (rA i) := fun i => (ρ i).toAlgebra
    letI : ∀ i, Algebra k (rA i) := fun i => ((ρ i).comp MvPolynomial.C).toAlgebra
    let A i := @CommAlgCat.of k _ (rA i) _ ((ρ i).comp MvPolynomial.C).toAlgebra
    letI : ∀ i, Algebra (MvPolynomial (Fin (r i)) k) (A i) := fun i => (ρ i).toAlgebra
    ∀ [IsDomain (finFieldTensor k (m+1) A)],
    let hconst (i : Fin (m+1)) (a : k) : χ i (proj i (MvPolynomial.C a)) = a := by
      change χ i ((Ideal.Quotient.mkₐ k (p i))
        (projectionPullback (fun j l => (frame i j l : k)) (MvPolynomial.C a))) = a
      simp [projectionPullback, ← MvPolynomial.algebraMap_eq]
    let φ (i : Fin (m+1)) : A i →ₐ[k] k := projectionChartPointAlgHom (proj i) (j i) 1 one_ne_zero (χ i).toRingHom (hconst i) (hnz i)
    ∀ (τ : ∀ i, A i →ₐ[k] MvPowerSeries (Fin (r i)) k),
    (∀ i a, MvPowerSeries.constantCoeff (τ i a) = φ i a) →
    (∀ (i : Fin (m+1)) (l : Fin (r i)), τ i ((etaleCoordinate (k := k) l : A i)) =
      (MvPowerSeries.C (φ i (etaleCoordinate (k := k) l : A i)) : MvPowerSeries (Fin (r i)) k) +
        (MvPowerSeries.X l : MvPowerSeries (Fin (r i)) k)) →
    let fr i := gradedPolynomialFrame (I i) (b i)
    let yc (i : Fin (m+1)) : γ i → A i := projectionChartComplementaryCoordinates (I i).quotientGrading (proj i) (fr i) (j i)
    ∀ (P : ∀ i, γ i → MvPolynomial (Option (Fin (r i))) k),
    (∀ i j, aeval (fun l ↦ l.elim (yc i j) (etaleCoordinate (k := k))) (P i j) = 0) →
    (∀ i j, φ i (aeval (fun l ↦ l.elim (yc i j) (etaleCoordinate (k := k))) (pderiv none (P i j))) ≠ 0) →
    ∀ (v0 : ∀ i, A i), (∀ i, φ i (v0 i) ≠ 0) →
    (∀ i, Algebra.FormallyEtale (MvPolynomial (Fin (r i)) k) (Localization.Away (v0 i))) →
    ∀ (dP sP : Fin (m+1) → ℕ), (∀ i j, (P i j).totalDegree ≤ dP i) →
    (∀ i j, (P i j).support.card ≤ sP i) →
    ∀ (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
    (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ)/a i.succ) →
    ∀ (s δ₀ : ℕ), 0 < s → δ₀ ≤ 2*s → ε*s ≤ δ₀ →
    let ht i := Height.logHeight (y i)
    let cost i := 1+∑ l, (F i l).logHeight
    (∀ i, logHeightAff (fun l : γ i ⊕ Fin (r i) ↦
      φ i (fullEtaleChartCoordinate (k := k) (σ := Fin (r i)) (yc i) l)) ≤ ht i + U) →
    (∀ i, logHeightAff (etaleJetHeightInput (φ i) (yc i) (P i)) ≤ Cjet*(ht i+cost i)) →
    let orig i := fun l => projectionChartReadCone (proj i) (j i) 1
      (Ideal.Quotient.mk (p i) (X l))
    ∀ {J : Type} [Finite J] (Q G : J → MvPolynomial (Σ i, σ i) k),
      (∀ j i, (Q j).IsWeightedHomogeneous
        (fun h => if h.1 = i then 1 else 0) (weightedAuxiliaryMultidegree a s δ₀ i)) →
      (∃ j t, t ∈ (Q j).support ∧ (Q j).coeff t = 1) →
    ∀ (Δ : ℝ),
    let H := ∑ i, (a i : ℝ)^2*cost i
    let T := ∑ i : Fin m, ((a i.castSucc : ℝ)^2*ht i.castSucc + (a i.succ : ℝ)^2*ht i.succ)
    let vec (q : Σ i, σ i) := finFieldTensorInclude k (m+1) A q.1 (orig q.1 q.2)
    let pt := finChartTensorLift (m+1) A φ
    (∀ i, logHeightAff (fun t : σ i × Option (γ i ⊕ Fin (r i)) ↦ projectionFrameInverse (b i) t.1 t.2) +
      (totalWeight k : ℝ) * ((Fintype.card (Σ i, σ i) : ℝ) + Fintype.card (Σ i, γ i ⊕ Fin (r i)) + 1) *
        Real.log 2 ≤ V) →
    (∀ i, (totalWeight k : ℝ) * Real.log (etaleJetRadiusConstant (max (dP i) 1) (max (sP i) 2)
      (Fintype.card (Fin (r i)))) ≤ J₁) →
    (∀ i, ((2 * (max (dP i) 1 + 2) : ℕ) : ℝ) ≤ E₁) →
    Height.logHeight (fun o : Σ j : J, (Q j).support ↦ (Q o.1).coeff o.2) ≤ L*(s:ℝ)*H →
    (s:ℝ)*(2*T-Δ-Wframe*H) ≤ Height.logHeight (fun j ↦ pt (aeval vec (G j))) →
    (∀ i j, aeval vec (Q i * G j - Q j * G i) = 0) → (∃ j, aeval vec (Q j) ≠ 0) →
    (∃ j, pt (aeval vec (G j)) ≠ 0) →
    (∃ i, (a i : ℝ)^2*ht i ≤ (2/ε)*Δ + Bctl*H) ∨
    (∃ (i : Fin (m+1)) (T : MvPolynomial (σ i) k), T.IsHomogeneous T.totalDegree ∧
      T ∉ p i ∧ MvPolynomial.aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
      (T.totalDegree : ℝ) ≤ Bctl ∧ (a i : ℝ)^2*T.logHeight ≤ Bctl*H) := by
  classical
  obtain ⟨K,hK,gap,hGap,hAlt⟩ := exists_selectedOriginalChartFrame_point_or_proper_cut
    (k := k) r σ γ ι index B D hm θ ε L V U J₁ E₁ Cjet Wframe hθ hθ₁ hε
    hL hV hU hJ₁ hE₁ hCjet hθK
  refine ⟨K,hK,gap,hGap,?_⟩
  intro I hPrime frame hframe j b hb hb0 hbs F hF hFI hCenter y hy p proj hfin hinj χ hχ hnz
    rA ρ A hA hconst φ τ hτ₀ hτX fr yc P hP hR v0 hv0 hEt dP sP hDP hSP a ha hgap s δ₀
    hs hδ₀ hδ₁ ht cost hc hj orig J hJ Q G hQ hNorm Δ H T vec pt
    hV' hJ' hE' hCoeff hFrame hCross hu' hg
  let FrameIndex := ULift.{u} J
  let num (f : FrameIndex) := Q f.down
  let den (f : FrameIndex) := G f.down
  have hCoeff' : Height.logHeight (fun o : Σ f : FrameIndex, (num f).support => (num o.1).coeff o.2) ≤
      (s:ℝ)*L*H :=
    (literalFrameULift_coeff_height Q).trans_le (by simpa only [mul_comm L (s:ℝ)] using hCoeff)
  have hFrame' : (s:ℝ)*(2*T-Δ-Wframe*H) ≤
      Height.logHeight (fun f : FrameIndex => pt (aeval vec (den f))) := by
    change _ ≤ Height.logHeight ((fun f => pt (aeval vec (G f))) ∘ Equiv.ulift)
    rwa [Height.logHeight_comp_equiv]
  have hBox (f : FrameIndex) (u : (Σ i, σ i) →₀ ℕ)
      (hu : u ∈ (num f).support) (i : Fin (m+1)) :
      monomialBlockDegree Sigma.fst u i ≤ weightedAuxiliaryMultidegree a s δ₀ i :=
    le_of_eq ((sigmaBlockDegree_iff_weightedHomogeneous (Q f.down)
      (weightedAuxiliaryMultidegree a s δ₀)).mpr (hQ f.down) u hu i)
  have hNorm' : ∃ o : Σ f : FrameIndex, (num f).support, (num o.1).coeff o.2 = 1 := by
    obtain ⟨f,u,hu,h⟩ := hNorm
    exact ⟨⟨⟨f⟩,u,hu⟩,h⟩
  have hCross' (f g : FrameIndex) : aeval vec (num f) * aeval vec (den g) =
      aeval vec (num g) * aeval vec (den f) := sub_eq_zero.mp
        (by simpa only [map_sub,map_mul] using hCross f.down g.down)
  have hn : ∃ f : FrameIndex, aeval vec (num f) ≠ 0 := by
    obtain ⟨f,h⟩ := hu'
    exact ⟨⟨f⟩,h⟩
  have hd : ∃ f : FrameIndex, pt (aeval vec (den f)) ≠ 0 := by
    obtain ⟨f,h⟩ := hg
    exact ⟨⟨f⟩,h⟩
  let hAltGeom := @hAlt I hPrime frame hframe j b hb hb0 hbs
    F hF hFI hCenter y hy hfin hinj hχ hnz hA
  let hAltJet := hAltGeom τ hτ₀ hτX P hP hR v0 hv0 hEt dP sP hDP hSP
  let hAltRay := @hAltJet a ha hgap s δ₀ hs hδ₀ hδ₁ hc hj FrameIndex (inferInstance : Finite FrameIndex)
  exact hAltRay num hBox hNorm' (fun f => aeval vec (den f)) Δ hV' hJ' hE' hCoeff' hFrame' hCross' hn hd

#print axioms exists_selectedOriginalChartFrame_point_or_literal_cut

end GonalityDensity
