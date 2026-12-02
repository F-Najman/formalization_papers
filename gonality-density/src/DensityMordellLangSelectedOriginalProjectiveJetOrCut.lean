import DensityMordellLangSelectOriginalProjectionChart

/-! # The cut or jet alternative on a canonically selected projective component -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Height

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For a homogeneous pure presentation, the bounded projection and the
normalized denominator are selected from the rational point itself.
The bad equation is proper on the selected component and vanishes on the
given projective representative. The good equations are on the actual chart. -/
theorem exists_selected_originalProjectiveChart_homogeneous_cut_or_uniform_jets
    {k α ι : Type u} [Field k] [NumberField k]
    [Fintype α] [Nonempty α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {n s : ℕ}
    (d₀ : ι → ℕ) (D : ℕ) (hd₀ : ∀ j, d₀ j ≤ D) (hs : s+(n+1) = Fintype.card α) :
    ∃ B L : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : ι → MvPolynomial α k), (∀ j, (F j).IsHomogeneous (d₀ j)) →
      let J := Ideal.span (Set.range F)
      (∀ q ∈ J.minimalPrimes, q.height = s) →
      ∀ (I : HomogeneousIdeal (homogeneousSubmodule α k)), I.toIdeal ∈ J.minimalPrimes →
        ∀ (x : α → k) (hx : ∀ f ∈ I.toIdeal, eval x f = 0), (∃ j, x j ≠ 0) →
      let χ := coneRationalEvaluation I.toIdeal x hx
      let H := I.quotientGrading
      let hCut := ∑ a, (F a).logHeight
      let hPoint := Height.logHeight x
      (∃ (T : MvPolynomial α k) (d : ℕ) (Z : Scheme.{u}) (j : Z ⟶ Proj H),
        d ≤ B+1 ∧ T.IsHomogeneous d ∧ T.totalDegree ≤ B+1 ∧
        T.logHeight ≤ C*(1+hCut) ∧ IsClosedImmersion j ∧
        Set.range j = (Proj.basicOpen H (Ideal.Quotient.mk I.toIdeal T) : Set (Proj H))ᶜ ∧
        Set.range j ≠ Set.univ ∧ T ∉ I.toIdeal ∧ eval x T = 0) ∨
      (∃ (M : Fin (n+1) → α → ℕ) (i : Fin (n+1))
        (b : Module.Basis (Option (ULift.{u} (Fin (Fintype.card α - (n+1))) ⊕ Fin n)) k (α → k)),
        (∀ l j, M l j ≤ L) ∧ (∀ l j, ∃ t : ℕ, t ≤ L ∧ b l j = (t:k)) ∧
        b none = (fun j => (M i j : k)) ∧
        (∀ j : Fin n, b (some (.inr j)) = fun l => (M (i.succAbove j) l : k)) ∧
        Ideal.span (Set.range (X : α → MvPolynomial α k)) ≤
          (Ideal.span (Set.range F ∪ Set.range
            (projectionLinearForm (fun i j => (M i j : k))))).radical ∧
        let g := gradedPolynomialProjection I (fun i j => (M i j : k))
        let p := gradedPolynomialFrame I b
        g.toRingHom.Finite ∧ Function.Injective g ∧
        χ (g (X i)) ≠ 0 ∧
        ∃ (hχ : IsUnit (χ (g (normalizedProjectionDenominator i 1)))),
        let hconst : ∀ a : k, χ (g (MvPolynomial.C a)) = a := fun a => by
          change χ ((Ideal.Quotient.mkₐ k I.toIdeal)
            (projectionPullback (fun i j => (M i j : k)) (MvPolynomial.C a))) = a
          simp [projectionPullback, ← MvPolynomial.algebraMap_eq]
        let A := projectionSourceChart g i 1
        let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
        letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
        letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
        let y : ULift.{u} (Fin (Fintype.card α - (n+1))) → A := projectionChartComplementaryCoordinates (σ := ULift.{u} (Fin (Fintype.card α - (n+1)))) H g p i
        let φ := projectionChartPointAlgHom g i 1 one_ne_zero χ.toRingHom hconst hχ
        ρ.Finite ∧ Function.Injective ρ ∧
        ∃ P : ULift.{u} (Fin (Fintype.card α - (n+1))) → MvPolynomial (Option (Fin n)) k,
          (∀ j, (P j).totalDegree ≤ B) ∧
          (∀ j, (P j).support.card ≤ 2^((n+1)*B)) ∧
          (∀ j, aeval (fun v : Option (Fin n) => v.elim (y j)
            (etaleCoordinate (k := k))) (P j) = 0) ∧
          let δ (j : ULift.{u} (Fin (Fintype.card α - (n+1)))) := aeval (fun v : Option (Fin n) => v.elim (y j)
            (etaleCoordinate (k := k))) (pderiv none (P j))
          Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.Away (∏ j, δ j)) ∧
          (∀ j, φ (δ j) ≠ 0) ∧
          ∃ τ : A →ₐ[k] MvPowerSeries (Fin n) k,
            (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
            (∀ j : Fin n, τ (etaleCoordinate (k := k) j) =
              MvPowerSeries.C (φ (etaleCoordinate (k := k) j)) + MvPowerSeries.X j) ∧
            logHeightAff (etaleJetHeightInput (σ := Fin n) (J := ULift.{u} (Fin (Fintype.card α - (n+1)))) φ y P) ≤ C*(1+hCut+hPoint)) := by
  classical
  let m := Fintype.card α - (n+1)
  obtain ⟨L,hL⟩ :=
    exists_selected_original_projection_chart (k := k) (α := α) d₀ hs
  obtain ⟨B,C,hC,h⟩ := exists_originalProjectiveChart_homogeneous_cut_or_uniform_jets
    (k := k) (α := α) (σ := ULift.{u} (Fin m)) (n := n) d₀ D L hd₀
  refine ⟨B,L,C,hC,?_⟩
  intro F hF J hPure I hI x hx hx₀ χ H hCut hPoint
  let : I.toIdeal.IsPrime := hI.isPrime
  have hFI : ∀ j, F j ∈ I.toIdeal := fun j => hI.le (Ideal.subset_span (Set.mem_range_self j))
  obtain ⟨M,i,b₀,hM,hb_orig,hb₀_orig,hbs_orig,hcenter,hfin,hinj,hi,hχ⟩ :=
    hL F hF hPure I hI x hx hx₀
  let E : Option (Fin m ⊕ Fin n) ≃ Option (ULift.{u} (Fin m) ⊕ Fin n) :=
    Equiv.optionCongr (Equiv.sumCongr Equiv.ulift.symm (Equiv.refl _))
  let b := b₀.reindex E
  have hb (l : Option (ULift.{u} (Fin m) ⊕ Fin n)) (j : α) : ∃ t : ℕ, t ≤ L ∧ b l j = (t:k) := by
    simpa only [b,Module.Basis.reindex_apply] using hb_orig (E.symm l) j
  have hb₀ : b none = fun j => (M i j : k) := by
    rw [show b = b₀.reindex E from rfl,Module.Basis.reindex_apply]
    rw [show E.symm none = none from rfl]
    exact hb₀_orig
  have hbs (l : Fin n) : b (some (.inr l)) = fun j => (M (i.succAbove l) j : k) := by
    rw [show b = b₀.reindex E from rfl,Module.Basis.reindex_apply]
    rw [show E.symm (some (.inr l)) = some (.inr l) from rfl]
    exact hbs_orig l
  let M' (i : Fin (n+1)) (j : α) : k := M i j
  let g := gradedPolynomialProjection I M'
  let p := gradedPolynomialFrame I b
  have hconst (a : k) : χ (g (MvPolynomial.C a)) = a := by
    change χ ((Ideal.Quotient.mkₐ k I.toIdeal) (projectionPullback M' (MvPolynomial.C a))) = a
    simp [projectionPullback, ← MvPolynomial.algebraMap_eq]
  let φ := projectionChartPointAlgHom g i 1 one_ne_zero χ.toRingHom hconst hχ
  have hPt : (fun a : α => χ (Ideal.Quotient.mk I.toIdeal (X a))) = x :=
    funext (coneRationalEvaluation_X I.toIdeal x hx)
  have hAlt := h I M' i b hb hb₀ hbs χ F hF hFI hcenter hfin hinj hχ
  rw [hPt] at hAlt
  rcases hAlt with ⟨Q,d,Z,j,hd,hQ,hQdeg,hQH,hj,hr,hproper,hpt⟩ | ⟨P,hPd,hP,hE,hδ,τ,hτ,hτX,hτH⟩
  · have hnot : Q ∉ I.toIdeal := by
      intro hq
      apply hproper
      rw [hr, Ideal.Quotient.eq_zero_iff_mem.mpr hq, Proj.basicOpen_zero]
      simp
    have hQzero : eval x Q = 0 := by
      rw [hr] at hpt
      have hQmem : Ideal.Quotient.mk I.toIdeal Q ∈ H d :=
        Submodule.mem_map.mpr ⟨Q,hQ,rfl⟩
      exact (chartPoint_mem_homogeneous_zero_iff H
        (g.map_mem ((isHomogeneous_X k i).C_mul (1:k)⁻¹)) χ.toRingHom hχ hQmem).mp hpt
    exact Or.inl ⟨Q,d,Z,j,hd,hQ,hQdeg,hQH,hj,hr,hproper,hnot,hQzero⟩
  · obtain ⟨hρf,hρi⟩ := projectionChartCoordinateHom_finite_injective g hfin hinj i 1 one_ne_zero
    have hPS (j : ULift.{u} (Fin m)) : (P j).support.card ≤ 2^((n+1)*B) := by
      refine (card_support_le_two_pow (P j)).trans (Nat.pow_le_pow_right (by decide) ?_)
      calc
        _ ≤ ∑ _ : Option (Fin n), B := Finset.sum_le_sum fun q _ =>
          (degreeOf_le_totalDegree (P j) q).trans (hPd j)
        _ = _ := by simp [Nat.add_comm]
    exact Or.inr ⟨M,i,b,hM,hb,hb₀,hbs,hcenter,hfin,hinj,hi,hχ,hρf,hρi,P,hPd,hPS,hP,hE,hδ,τ,hτ,hτX,hτH⟩

#print axioms exists_selected_originalProjectiveChart_homogeneous_cut_or_uniform_jets

end GonalityDensity
