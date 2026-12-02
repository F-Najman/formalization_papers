import DensityMordellLangActualChartFrameAlternative
import DensityMordellLangOriginalTensorNumeratorCut
import DensityMordellLangWeightedJetDegreeScale

namespace GonalityDensity

open MvPolynomial Finset Matrix Height AdmissibleAbsValues
open scoped ENNReal
universe u

variable {k : Type u} [Field k] [NumberField k]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The actual frame estimate either bounds one weighted height or gives an
actual proper original-factor cut with bounded weighted arithmetic cost. -/
theorem exists_actualChartFrame_point_or_proper_cut
    {m N : ℕ} (r : Fin (m+1) → ℕ) (σ γ : Fin (m+1) → Type u)
    [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)] [∀ i, DecidableEq (σ i)]
    [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    (index : Fin N ≃ (Σ i, Fin (r i)))
    (B B₀ E₀ C₀ : ℕ) (hC₀ : 1 ≤ C₀) (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
    (hm : 0 < m)
    (θ ε L V U J₁ E₁ Cjet Wframe : ℝ)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hε : 0 < ε)
    (hL : 0 ≤ L) (hV : 0 ≤ V) (hU : 0 ≤ U) (hJ₁ : 0 ≤ J₁) (hE₁ : 0 ≤ E₁) (hCjet : 0 ≤ Cjet)
    (hθK : θ * concreteChartUniformLoss
      (5 * (totalWeight k * (Fintype.card (Σ i, γ i ⊕ Fin (r i)) +
        Fintype.card (Σ i, Fin (r i)) + 1) * Real.log 2)) L V U J₁ E₁ Cjet ≤ ε/2) :
    ∃ Bctl : ℝ, 0 < Bctl ∧ ∃ C : ℕ, 1 ≤ C ∧
    ∀ (A : Fin (m+1) → CommAlgCat.{u} k) [IsDomain (finFieldTensor k (m+1) A)]
      [∀ i, Algebra (MvPolynomial (Fin (r i)) k) (A i)]
      [∀ i, IsScalarTower k (MvPolynomial (Fin (r i)) k) (A i)],
    let f : ∀ i, MvPolynomial (Fin (r i)) k →ₐ[k] A i := fun i ↦
      (Algebra.ofId (MvPolynomial (Fin (r i)) k) (A i)).restrictScalars k
    
    (∀ i, (f i).toRingHom.Finite) → (∀ i, Function.Injective (f i)) →
    ∀ (x : ∀ i, Option (γ i ⊕ Fin (r i)) → A i), (∀ i, x i none = 1) → (∀ i, Algebra.adjoin k (Set.range (x i)) = ⊤) →
    ∀ (frame : ∀ i, Fin (r i+1) → σ i → ℕ), (∀ i l j, frame i l j ≤ B) →
    ∀ (p : ∀ i, Ideal (MvPolynomial (σ i) k)) [∀ i, (p i).IsPrime],
    (∀ i, Function.Injective ((Ideal.Quotient.mkₐ k (p i)).comp
      (projectionPullback (fun j l ↦ (frame i j l : k))))) →
    ∀ (j : ∀ i, Fin (r i+1)) (y : ∀ i, σ i → k),
    (∀ i, MvPolynomial.aeval (y i) (projectionLinearForm (fun l a ↦ (frame i l a : k)) (j i)) ≠ 0) →
    ∀ (φ : ∀ i, A i →ₐ[k] k) (τ : ∀ i, A i →ₐ[k] MvPowerSeries (Fin (r i)) k),
    (∀ i a, MvPowerSeries.constantCoeff (τ i a) = φ i a) →
    (∀ (i : Fin (m+1)) (l : Fin (r i)), τ i (etaleCoordinate (k := k) l) =
      MvPowerSeries.C (φ i (etaleCoordinate (k := k) l)) + MvPowerSeries.X l) →
    (∀ (i : Fin (m+1)) (l : Fin (r i)), φ i (etaleCoordinate (k := k) l) =
      factorParameterChartCoordinates (k := k) (frame i) (j i) (y i) l) →
    ∀ (yc : ∀ i, γ i → A i) (P : ∀ i, γ i → MvPolynomial (Option (Fin (r i))) k),
    (∀ i l, x i (some l) = fullEtaleChartCoordinate (k := k) (σ := Fin (r i)) (yc i) l) →
    (∀ i j, aeval (fun l ↦ l.elim (yc i j) (etaleCoordinate (k := k))) (P i j) = 0) →
    (∀ i j, φ i (aeval (fun l ↦ l.elim (yc i j) (etaleCoordinate (k := k))) (pderiv none (P i j))) ≠ 0) →
    ∀ (v0 : ∀ i, A i), (∀ i, φ i (v0 i) ≠ 0) →
    (∀ i, Algebra.FormallyEtale (MvPolynomial (Fin (r i)) k) (Localization.Away (v0 i))) →
    ∀ (dP sP : Fin (m+1) → ℕ), (∀ i j, (P i j).totalDegree ≤ dP i) →
    (∀ i j, (P i j).support.card ≤ sP i) →
    ∀ (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
    (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ)/a i.succ) →
    ∀ (s δ₀ : ℕ), 0 < s → δ₀ ≤ 2*s → ε*s ≤ δ₀ →
    ∀ {I : Fin (m+1) → Type u} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)],
    ∀ (u : ∀ i, I i → A i) (j₀ : ∀ i, I i), (∀ i, u i (j₀ i) = 1) →
    Fintype.card (∀ i, I i) ≤ B₀ →
    ∀ (δ : ∀ i, MvPolynomial (Fin (r i)) k), (∀ i, δ i ≠ 0) →
    ∀ (M : ∀ i, Option (γ i ⊕ Fin (r i)) → Matrix (I i) (I i) (MvPolynomial (Fin (r i)) k)),
      (∀ i l j, f i (δ i) * (x i l * u i j) = ∑ t, f i (M i l t j) * u i t) →
      (∀ i l a b t, (M i l a b).degreeOf t ≤ E₀) →
    ∀ {Vcoef : Fin (m+1) → Type u} [∀ i, Finite (Vcoef i)] (v : ∀ i, Vcoef i → k),
      (∀ i l a b t, (M i l a b).coeff t = 0 ∨ ∃ e, (M i l a b).coeff t = v i e) →
    ∀ (S₀ : Fin (m+1) → ℕ), (∀ i l a b, (M i l a b).support.card ≤ S₀ i) →
      (∀ i, Fintype.card (I i) * S₀ i ≤ C₀) →
    ∀ (ht cost : Fin (m+1) → ℝ), (∀ i, 0 ≤ ht i) → (∀ i, 1 ≤ cost i) →
    (∀ i, logHeightAff (v i) ≤ A₀*cost i) →
    (∀ i, logHeightAff (fun l : γ i ⊕ Fin (r i) ↦
      φ i (fullEtaleChartCoordinate (k := k) (σ := Fin (r i)) (yc i) l)) ≤ ht i + U) →
    (∀ i, logHeightAff (etaleJetHeightInput (φ i) (yc i) (P i)) ≤ Cjet*(ht i+cost i)) →
    ∀ (b : ∀ i, Module.Basis (Option (γ i ⊕ Fin (r i))) k (σ i → k)),
      (∀ i j l, ∃ t : ℕ, t ≤ B ∧ b i j l = (t : k)) →
    ∀ (orig : ∀ i, σ i → A i),
      (∀ i l, orig i l = MvPolynomial.aeval (fun t ↦ x i (some t)) (originalProjectionAffineForm (b i) l)) →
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
  let θ' := θ/5
  let K := concreteChartUniformLoss
    (5 * (totalWeight k * (Fintype.card (Σ i, γ i ⊕ Fin (r i)) +
      Fintype.card (Σ i, Fin (r i)) + 1) * Real.log 2)) L V U J₁ E₁ Cjet
  let Bpoint := (2/ε)*(Wframe+2*K+ε/2)
  obtain ⟨Bcut,hBcut,C,hC,hcut⟩ := exists_originalTensorNumerator_cut (k := k)
    r σ γ index B B₀ E₀ C₀ hC₀ A₀ hA₀ L θ' hL (by dsimp [θ']; linarith)
  refine ⟨max Bpoint Bcut,hBcut.trans_le (le_max_right _ _),C,hC,?_⟩
  intro A _ _ _ f hf hfi x hUnit hx frame hframe p _ hp j y hy φ τ hτ₀ hτX hParam yc P hSome hP hR
    v0 hv0 hEt dP sP hDP hSP a ha hgap s δ₀ hs hδ₀ hδ₁
    I _ _ bU j₀ hu hB δ hδ M hM hMD V' _ v hv S₀ hS₀ hCS ht cost hht hcost hVH hc hj
    b hb orig hOrig J _ Q hQ hNorm g Δ H T u pt hV' hJ' hE' hCoeff hFrame hCross hu' hg
  have hOrig' (i : Fin (m+1)) (l : σ i) :
      orig i l = aeval (fullEtaleChartCoordinate (k := k) (σ := Fin (r i)) (yc i)) (originalProjectionAffineForm (b i) l) := by
    simpa only [hSome] using hOrig i l
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (zero_le_one.trans (hcost i))
  have hAlt := actual_chart_frame_alternative A hm b φ τ hτ₀ hτX yc P hP hR v0 hv0 hEt dP sP hDP hSP
    orig hOrig' a ha s δ₀ s hs hδ₀ hs le_rfl θ ε hθ hθ₁ hε hδ₁ Q hQ hNorm g ht cost hht hcost
    L V U J₁ E₁ Cjet Wframe Δ hL hV hU hJ₁ hE₁ hCjet hc hj (by simpa only [Nat.cast_add] using hθK) hV' hJ' hE' hCoeff hFrame hCross hu' hg
  rcases hAlt with ⟨i,hi⟩ | hHigh
  · have hi' : (a i : ℝ)^2*ht i ≤ (2/ε)*Δ + Bpoint*H := by
      simpa only [Bpoint,K,Nat.cast_add] using hi
    exact Or.inl ⟨i,hi'.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left Bpoint Bcut) hH) _)⟩
  · let D := 5*s
    have hD : 0 < D := Nat.mul_pos (by decide) hs
    let hcutCost i := cost i - 1
    have hCost₀ (i : Fin (m+1)) : 0 ≤ hcutCost i := sub_nonneg.mpr (hcost i)
    have hCost (i : Fin (m+1)) : 1+hcutCost i = cost i := by dsimp [hcutCost]; ring
    have hCutH : (∑ i, (a i : ℝ)^2*(1+hcutCost i)) = H := by simp only [hCost,H]
    have hCoeff' : Height.logHeight (fun o : Σ j : J, (Q j).support ↦ (Q o.1).coeff o.2) ≤ L*D*H := by
      exact hCoeff.trans (by
        dsimp [D]
        push_cast
        nlinarith [mul_nonneg (mul_nonneg hL (Nat.cast_nonneg (α := ℝ) s)) hH])
    have hQ' (j : J) (t : (Σ i, σ i) →₀ ℕ) (ht : t ∈ (Q j).support) (i : Fin (m+1)) :
        monomialBlockDegree Sigma.fst t i ≤ D*(a i)^2 := by
      apply (hQ j t ht i).trans
      dsimp [weightedAuxiliaryMultidegree,D]
      have hh := Nat.mul_le_mul (Nat.sub_le (2*s) δ₀)
        (Nat.mul_le_mul_left ((a i)^2) (adjacentFactorMultiplicity_le_two i))
      rw [show (2*s)*((a i)^2*2) = 4*s*(a i)^2 by ring] at hh
      exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right s (by decide)))
    have hτ' (i : Fin (m+1)) (l : Fin (r i)) :
        τ i (f i (MvPolynomial.X l)) = MvPowerSeries.C
          (factorParameterChartCoordinates (k := k) (frame i) (j i) (y i) l) + MvPowerSeries.X l := by
      change τ i (etaleCoordinate (k := k) l) = _
      rw [hτX,hParam]
    have hHigh' : ∃ l : J, u l ≠ 0 ∧ chartProductTaylor A τ (u l) ∈
        weightedJetIdeal (fun i ↦ (↑(D*(a i.1)^2) : ℝ≥0∞)⁻¹) (ENNReal.ofReal θ') := by
      obtain ⟨l,hl,hjet⟩ := hHigh
      exact ⟨l,hl,by simpa [D,θ',mul_assoc] using
        mem_weightedJetIdeal_of_degreeScale 5 (by decide) θ hjet⟩
    obtain ⟨i,F,hF,hFp,hFy,hFpos,hFD,hFH⟩ :=
      hcut A f hf hfi x hUnit hx frame hframe p hp j y hy τ hτ' a ha hgap D hD
        bU j₀ hu hB δ hδ M hM hMD v hv S₀ hS₀ hCS hcutCost hCost₀
        (fun i ↦ by rw [hCost]; exact hVH i) b hb orig hOrig Q hQ' hNorm
        (by rwa [hCutH]) hHigh'
    refine Or.inr ⟨i,F,hF,hFp,hFy,hFpos,hFD.trans (le_max_right _ _),hFH.trans ?_⟩
    rw [hCutH]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hH

end GonalityDensity

#print axioms GonalityDensity.exists_actualChartFrame_point_or_proper_cut
