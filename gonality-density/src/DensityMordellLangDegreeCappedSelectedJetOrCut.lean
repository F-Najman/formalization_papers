import DensityMordellLangSelectedOriginalProjectiveJetOrCut

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Height

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The selected projective chart constants can be fixed using a degree
cap, with the homogeneous degrees of the individual cuts allowed to vary. -/
theorem exists_degreeCapped_selected_originalProjectiveChart_homogeneous_cut_or_uniform_jets
    {k α ι : Type u} [Field k] [NumberField k]
    [Fintype α] [Nonempty α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {n s : ℕ}
    (D : ℕ) (hs : s+(n+1) = Fintype.card α) :
    ∃ B L : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : ι → MvPolynomial α k), (∀ j, ∃ d ≤ D, (F j).IsHomogeneous d) →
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
  choose B L C hC h using fun d : ι → Fin (D+1) =>
    exists_selected_originalProjectiveChart_homogeneous_cut_or_uniform_jets
      (k := k) (α := α) (fun j => (d j : ℕ)) D (fun j => Nat.lt_succ_iff.mp (d j).isLt) hs
  let B₀ := Finset.univ.sup B
  let L₀ := Finset.univ.sup L
  let C₀ := ∑ d, C d
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun d _ => hC d
  refine ⟨B₀,L₀,C₀,hC₀,?_⟩
  intro F hF J hPure I hI x hx hx₀ χ H hCut hPoint
  choose d hd hh using hF
  let e (j : ι) : Fin (D+1) := ⟨d j, Nat.lt_succ_iff.mpr (hd j)⟩
  have hBe : B e ≤ B₀ := Finset.le_sup (f := B) (Finset.mem_univ e)
  have hLe : L e ≤ L₀ := Finset.le_sup (f := L) (Finset.mem_univ e)
  have hCe : C e ≤ C₀ := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ e)
  have hCut₀ : 0 ≤ hCut := Finset.sum_nonneg fun j _ => MvPolynomial.logHeight_nonneg _
  have hPoint₀ : 0 ≤ hPoint := Height.logHeight_nonneg _
  rcases h e F hh hPure I hI x hx hx₀ with
    ⟨T,d,Z,j,hd,hT,hTd,hTH,hj,hr,hproper,hnot,hvan⟩ |
    ⟨M,i,b,hM,hb,hnone,hsucc,hcenter,hfin,hinj,hi,hχ,hρf,hρi,P,hPd,hPs,hP,hE,hδ,τ,hτ,hτX,hτH⟩
  · have hTH' : T.logHeight ≤ C₀*(1+hCut) :=
      hTH.trans (mul_le_mul_of_nonneg_right hCe (by positivity))
    exact Or.inl ⟨T,d,Z,j,hd.trans (Nat.succ_le_succ hBe),hT,hTd.trans (Nat.succ_le_succ hBe),
      hTH',hj,hr,hproper,hnot,hvan⟩
  · refine Or.inr ⟨M,i,b,(fun l j => (hM l j).trans hLe),?_,hnone,hsucc,hcenter,hfin,hinj,hi,hχ,hρf,hρi,
      P,(fun j => (hPd j).trans hBe),?_,hP,hE,hδ,τ,hτ,hτX,?_⟩
    · intro l j
      obtain ⟨q,hq,hql⟩ := hb l j
      exact ⟨q,hq.trans hLe,hql⟩
    · intro j
      exact (hPs j).trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left (n+1) hBe))
    · exact hτH.trans (mul_le_mul_of_nonneg_right hCe (by positivity))

#print axioms exists_degreeCapped_selected_originalProjectiveChart_homogeneous_cut_or_uniform_jets

end GonalityDensity
