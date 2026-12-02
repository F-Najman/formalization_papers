import DensityMordellLangActualProjectiveJetOrCut
import DensityMordellLangActualProjectionFrame

/-! # Projective chart dichotomy in the original coordinates -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Height

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A bounded projection frame lets the proper cut be returned in the original
projective coordinates. The cut height depends linearly on the containing
equations, while the actual Taylor input may also depend on the point height. -/
theorem exists_originalProjectiveChart_homogeneous_cut_or_uniform_jets
    {k α σ ι : Type u} [Field k] [NumberField k]
    [Fintype α] [Nonempty α] [DecidableEq α]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {n : ℕ}
    (d₀ : ι → ℕ) (D L : ℕ) (hd₀ : ∀ i, d₀ i ≤ D) :
    ∃ B : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : HomogeneousIdeal (homogeneousSubmodule α k))
      [IsDomain (MvPolynomial α k ⧸ I.toIdeal)]
      (M : Fin (n+1) → α → k) (i : Fin (n+1))
      (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k))
      (_hb : ∀ i j, ∃ t : ℕ, t ≤ L ∧ b i j = (t : k))
      (_hzero : b none = M i)
      (_hsucc : ∀ j : Fin n, b (some (Sum.inr j)) = M (i.succAbove j))
      (χ : (MvPolynomial α k ⧸ I.toIdeal) →ₐ[k] k)
      (F : ι → MvPolynomial α k) (_hF : ∀ a, (F a).IsHomogeneous (d₀ a))
      (_hFvan : ∀ a, F a ∈ I.toIdeal)
      (_hCenter : Ideal.span (Set.range (X : α → MvPolynomial α k)) ≤
        (Ideal.span (Set.range F ∪ Set.range (projectionLinearForm M))).radical),
      let H := I.quotientGrading
      let g := gradedPolynomialProjection I M
      let p := gradedPolynomialFrame I b
      let hCut := ∑ a, (F a).logHeight
      let hPoint := Height.logHeight (fun a : α => χ (Ideal.Quotient.mk I.toIdeal (X a)))
      g.toRingHom.Finite → Function.Injective g →
      ∀ (hχ : IsUnit (χ (g (normalizedProjectionDenominator i 1)))),
      let hconst : ∀ a : k, χ (g (MvPolynomial.C a)) = a := fun a => by
        change χ ((Ideal.Quotient.mkₐ k I.toIdeal)
          (projectionPullback M (MvPolynomial.C a))) = a
        simp [projectionPullback, ← algebraMap_eq]
      let A := projectionSourceChart g i 1
      let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
      letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
      letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
      let y := projectionChartComplementaryCoordinates H g p i
      let φ := projectionChartPointAlgHom g i 1 one_ne_zero χ.toRingHom hconst hχ
      (∃ (T : MvPolynomial α k)
        (d : ℕ) (Z : Scheme.{u}) (j : Z ⟶ Proj H),
        d ≤ B + 1 ∧ T.IsHomogeneous d ∧ T.totalDegree ≤ B + 1 ∧
        T.logHeight ≤ C * (1+hCut) ∧ IsClosedImmersion j ∧
        Set.range j = (Proj.basicOpen H (Ideal.Quotient.mk I.toIdeal T) : Set (Proj H))ᶜ ∧
        Set.range j ≠ Set.univ ∧
        Proj.awayι H _ (g.map_mem ((isHomogeneous_X k i).C_mul (1:k)⁻¹))
          Nat.one_pos
          (PrimeSpectrum.comap φ.toRingHom (IsLocalRing.closedPoint k)) ∈ Set.range j) ∨
      (∃ P : σ → MvPolynomial (Option (Fin n)) k,
        (∀ j, (P j).totalDegree ≤ B) ∧
        (∀ j, MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (y j)
          (etaleCoordinate (k := k))) (P j) = 0) ∧
        let δ (j : σ) := MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (y j)
          (etaleCoordinate (k := k))) (pderiv none (P j))
        Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.Away (∏ j, δ j)) ∧
        (∀ j, φ (δ j) ≠ 0) ∧
        ∃ τ : A →ₐ[k] MvPowerSeries (Fin n) k,
          (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
          (∀ j : Fin n, τ (etaleCoordinate (k := k) j) =
            MvPowerSeries.C (φ (etaleCoordinate (k := k) j)) + MvPowerSeries.X j) ∧
          logHeightAff (etaleJetHeightInput φ y P) ≤ C * (1+hCut+hPoint)) := by
  classical
  obtain ⟨B,C,hC,h⟩ :=
    exists_actualProjectiveChart_homogeneous_cut_or_uniform_jets
      (k := k) (σ := σ) (n := n) d₀ D hd₀
  obtain ⟨U,hU,hU'⟩ := exists_uniform_projectionFrame_height
    (k := k) (α := α) (β := Option (σ ⊕ Fin n)) L
  obtain ⟨E,hE,hE'⟩ := exists_uniform_projectionFrame_equation_height
    (k := k) (α := α) (β := Option (σ ⊕ Fin n)) L (max D (B+1))
  let C₀ := (Fintype.card ι : ℝ) * E
  let C₁ := totalWeight k * Real.log (Nat.card α) + U
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by
    refine add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg ?_)) hU
    exact_mod_cast Nat.card_pos (α := α)
  let A₀ := C * (1+C₀+C₁) + E
  refine ⟨B,A₀,by dsimp [A₀]; positivity,?_⟩
  intro I _ M i b hb hzero hsucc χ F hF hFvan hCenter H g p hCut hPoint hg hi hχ
    hconst A ρ y φ
  let F' := fun a => projectionPullback (projectionFrameInverse b) (F a)
  have hF' (a : ι) : (F' a).IsHomogeneous (d₀ a) :=
    projectionPullback_homogeneous _ (hF a)
  have hback (P : MvPolynomial α k) :
      p (projectionPullback (projectionFrameInverse b) P) = Ideal.Quotient.mk I.toIdeal P := by
    change Ideal.Quotient.mk _ ((projectionPullback b).comp
      (projectionPullback (projectionFrameInverse b)) P) = _
    rw [(projectionPullback_inverse b).1]
    rfl
  have hvan (a : ι) : p (F' a) = 0 :=
    (hback (F a)).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hFvan a))
  have hcenter := projectionFrame_center_condition F b M i hzero hsucc hCenter
  have hx : χ.toRingHom.comp (Ideal.Quotient.mk I.toIdeal) =
      MvPolynomial.eval (fun a : α => χ (Ideal.Quotient.mk I.toIdeal (X a))) := by
    have hh := show χ.comp (Ideal.Quotient.mkₐ k I.toIdeal) = MvPolynomial.aeval _ by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X]
    exact congrArg AlgHom.toRingHom hh
  have hp := gradedPolynomialFrame_point_height I b _ χ.toRingHom hx
  have hp' : Height.logHeight (fun v : Option (σ ⊕ Fin n) => χ (p (X v))) ≤ hPoint + C₁ := by
    refine hp.trans ?_
    have hb' := (hU' b hb).1
    change totalWeight k * Real.log (Nat.card α) +
      Height.logHeight (fun v : Option (σ ⊕ Fin n) × α => b v.1 v.2) + hPoint ≤ hPoint + C₁
    dsimp only [C₁]
    linarith only [hb']
  obtain ⟨hFwd,hBack⟩ := hE' b hb
  have hf' : ∑ a, (F' a).logHeight ≤ hCut + C₀ := by
    calc
      _ ≤ ∑ a, ((F a).logHeight + E) :=
        Finset.sum_le_sum fun a _ => hBack (hF a) ((hd₀ a).trans (le_max_left ..))
      _ = _ := by simp [hCut,C₀,Finset.sum_add_distrib,nsmul_eq_mul]
  obtain ⟨hpC,hp0,hpX⟩ := gradedPolynomialFrame_compatibility I M b i hzero hsucc
  obtain ⟨P,hPd,hPv,hPder,hAlt⟩ := h H g p hg hi (gradedPolynomialFrame_surjective I b)
    i hpC hp0 hpX χ.toRingHom hconst hχ F' hF' hvan hcenter
  have hCut0 : 0 ≤ hCut := Finset.sum_nonneg fun j _ => MvPolynomial.logHeight_nonneg _
  have hPoint0 : 0 ≤ hPoint := Height.logHeight_nonneg _
  rcases hAlt with ⟨T,e,Z,j,he,hT,hTd,hTH,hj,hr,hproper,hpt⟩ | ⟨hEt,hGood,τ,hτ,hX,hJet⟩
  · let Q := projectionPullback b T
    have hQ : Q.IsHomogeneous e := projectionPullback_homogeneous b hT
    have hQh := hFwd hT (he.trans (le_max_right ..))
    have hq : Q.logHeight ≤ A₀ * (1+hCut) := by
      have hh := mul_le_mul_of_nonneg_left (add_le_add_right hf' 1) hC
      calc
        _ ≤ T.logHeight + E := hQh
        _ ≤ C * (1 + ∑ a, (F' a).logHeight) + E := add_le_add_left hTH E
        _ ≤ C * (1 + (hCut+C₀)) + E := add_le_add_left hh E
        _ ≤ _ := by
          dsimp only [A₀]
          nlinarith [mul_nonneg hC hC₁, mul_nonneg (mul_nonneg hC hC₀) hCut0,
            mul_nonneg (mul_nonneg hC hC₁) hCut0, mul_nonneg hE hCut0]
    exact Or.inl ⟨Q,e,Z,j,he,hQ,hQ.totalDegree_le.trans he,hq,hj,hr,hproper,hpt⟩
  · refine Or.inr ⟨P,hPd,hPv,hEt,hGood,τ,hτ,hX,hJet.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hf' 1) hp') hC
    refine hh.trans ?_
    dsimp only [A₀]
    nlinarith [mul_nonneg (mul_nonneg hC hC₀) hCut0,
      mul_nonneg (mul_nonneg hC hC₁) hCut0, mul_nonneg hE hCut0,
      mul_nonneg (mul_nonneg hC hC₀) hPoint0,
      mul_nonneg (mul_nonneg hC hC₁) hPoint0, mul_nonneg hE hPoint0]

#print axioms exists_originalProjectiveChart_homogeneous_cut_or_uniform_jets

end GonalityDensity
