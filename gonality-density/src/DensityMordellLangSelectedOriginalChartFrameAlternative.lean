import DensityMordellLangSelectedChartMatrixFamily

open MvPolynomial Finset Height AdmissibleAbsValues
namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k]
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The good selected charts give a weighted height bound or a proper cut
through an original factor point, with matrix bounds from the original cuts. -/
theorem exists_selectedOriginalChartFrame_point_or_proper_cut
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
    ∀ {J : Type u} [Finite J] (Q : J → MvPolynomial (Σ i, σ i) k),
      (∀ j, ∀ t ∈ (Q j).support, ∀ i,
        monomialBlockDegree Sigma.fst t i ≤ weightedAuxiliaryMultidegree a s δ₀ i) →
      (∃ o : Σ j : J, (Q j).support, (Q o.1).coeff o.2 = 1) →
    ∀ (g : J → finFieldTensor k (m+1) A) (Δ : ℝ),
    let H := ∑ i, (a i : ℝ)^2*cost i
    let T := ∑ i : Fin m, ((a i.castSucc : ℝ)^2*ht i.castSucc + (a i.succ : ℝ)^2*ht i.succ)
    let u j := aeval (fun q : Σ i, σ i ↦ finFieldTensorInclude k (m+1) A q.1 (orig q.1 q.2)) (Q j)
    let pt := finChartTensorLift (m+1) A φ
    (∀ i, logHeightAff (fun t : σ i × Option (γ i ⊕ Fin (r i)) ↦ projectionFrameInverse (b i) t.1 t.2) +
      (totalWeight k : ℝ) * ((Fintype.card (Σ i, σ i) : ℝ) + Fintype.card (Σ i, γ i ⊕ Fin (r i)) + 1) *
        Real.log 2 ≤ V) →
    (∀ i, (totalWeight k : ℝ) * Real.log (etaleJetRadiusConstant (max (dP i) 1) (max (sP i) 2)
      (Fintype.card (Fin (r i)))) ≤ J₁) →
    (∀ i, ((2 * (max (dP i) 1 + 2) : ℕ) : ℝ) ≤ E₁) →
    Height.logHeight (fun o : Σ j : J, (Q j).support ↦ (Q o.1).coeff o.2) ≤ (s:ℝ)*L*H →
    (s:ℝ)*(2*T-Δ-Wframe*H) ≤ Height.logHeight (fun j ↦ pt (g j)) →
    (∀ i j, u i * g j = u j * g i) → (∃ j, u j ≠ 0) → (∃ j, pt (g j) ≠ 0) →
    (∃ i, (a i : ℝ)^2*ht i ≤ (2/ε)*Δ + Bctl*H) ∨
    (∃ (i : Fin (m+1)) (T : MvPolynomial (σ i) k), T.IsHomogeneous T.totalDegree ∧
      T ∉ p i ∧ MvPolynomial.aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
      (T.totalDegree : ℝ) ≤ Bctl ∧ (a i : ℝ)^2*T.logHeight ≤ Bctl*H) := by
  classical
  obtain ⟨B₀,E₀,C₀,hC₀,A₀,hA₀,hMat⟩ :=
    exists_selectedChart_matrix_family (k := k) r σ γ ι B D
  obtain ⟨Bctl,hBctl,C,hC,h⟩ :=
    exists_actualChartFrame_point_or_proper_cut (k := k) r σ γ index B B₀ E₀ C₀ hC₀ A₀ hA₀ hm
      θ ε L V U J₁ E₁ Cjet Wframe hθ hθ₁ hε hL hV hU hJ₁ hE₁ hCjet hθK
  refine ⟨Bctl,hBctl,C,hC,?_⟩
  intro I hPrime frame hframe j b hb hb0 hbs F hF hFI hCenter y hy p proj hfin hinj χ hχ hnz
    rA ρ A hA hconst φ τ hτ₀ hτX fr yc P hP hR v0 hv0 hEt dP sP hDP hSP a ha hgap s δ₀
    hs hδ₀ hδ₁ ht cost hc hj orig J _ Q hQ hNorm g Δ H T u pt hV' hJ' hE' hCoeff hFrame hCross hu' hg
  letI : ∀ i, Algebra (MvPolynomial (Fin (r i)) k) (A i) := fun i => (ρ i).toAlgebra
  letI : ∀ i, SMul (MvPolynomial (Fin (r i)) k) (A i) := fun i => (ρ i).toAlgebra.toSMul
  letI : ∀ i, SMul k (A i) := fun i => ((ρ i).comp MvPolynomial.C).toAlgebra.toSMul
  letI : ∀ i, IsScalarTower k (MvPolynomial (Fin (r i)) k) (A i) :=
    fun i => @IsScalarTower.of_algebraMap_eq k (MvPolynomial (Fin (r i)) k) (A i)
      _ _ _ _ (ρ i).toAlgebra ((ρ i).comp MvPolynomial.C).toAlgebra (fun _ => rfl)
  letI : ∀ i, IsDomain (MvPolynomial (σ i) k ⧸ (I i).toIdeal) := fun _ => inferInstance
  let x i := fun l => projectionChartReadCone (proj i) (j i) 1 (fr i (X l))
  have hCoord i := selectedChart_exact_coordinates (I i) (frame i) (j i) (b i) (hb0 i) (hbs i)
  have hPoint i := selectedChart_exact_parameter_point (I i) (frame i) (j i) (y i) (hy i) (hχ i)
  have hRho i := projectionChartCoordinateHom_finite_injective (proj i) (hfin i) (hinj i) (j i) 1 one_ne_zero
  obtain ⟨N,E,j₀,δ,M,v,S,hu,hδ,hRank,hM,hMD,hMV,hMS,hCS,hV⟩ :=
    hMat I frame j b hb hb0 hbs F hF hFI hCenter hinj
  have hht (i : Fin (m+1)) : 0 ≤ ht i := Height.logHeight_nonneg _
  have hcost (i : Fin (m+1)) : 1 ≤ cost i := le_add_of_nonneg_right
    (Finset.sum_nonneg fun l _ => MvPolynomial.logHeight_nonneg _)
  have hParam i l := (hPoint i).2 (hconst i) (hnz i) l
  exact h A (fun i => (hRho i).1) (fun i => (hRho i).2)
    x (fun i => (hCoord i).1) (fun i => (hCoord i).2.1) frame hframe p hinj j y
    (fun i => (hPoint i).1) φ τ hτ₀ hτX hParam yc P (fun i => (hCoord i).2.2.1)
    hP hR v0 hv0 hEt dP sP hDP hSP a ha hgap s δ₀ hs hδ₀ hδ₁
    _ j₀ hu hRank δ hδ M hM hMD v hMV S hMS hCS ht cost hht hcost hV hc hj
    b hb orig (fun i => (hCoord i).2.2.2) Q hQ hNorm g Δ hV' hJ' hE' hCoeff hFrame hCross hu' hg

#print axioms exists_selectedOriginalChartFrame_point_or_proper_cut

end GonalityDensity
