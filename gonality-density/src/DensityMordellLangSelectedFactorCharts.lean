import DensityMordellLangDegreeCappedSelectedJetOrCut
import DensityMordellLangSelectedProjGeometricIntegrality

/-! # The uniform selection across the actual descending factors -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Height

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A good selected factor has intrinsic geometric integrality, a bounded
normalized frame, and the actual formally étale Taylor input. -/
def SelectedFactorGood
    {k α ι : Type u} [Field k] [NumberField k] [Fintype α] {n : ℕ}
    (F : ι → MvPolynomial α k) (I : HomogeneousIdeal (homogeneousSubmodule α k)) (x : α → k)
    (hx : ∀ f ∈ I.toIdeal, eval x f = 0) (hCut : ℝ) (B L : ℕ) (C : ℝ) : Prop :=
  let χ := coneRationalEvaluation I.toIdeal x hx
  let H := I.quotientGrading
  let hPoint := Height.logHeight x
  GeometricallyIntegral (Proj.toSpecCoeff H) ∧
  ∃ (M : Fin (n+1) → α → ℕ) (i : Fin (n+1))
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
            logHeightAff (etaleJetHeightInput (σ := Fin n) (J := ULift.{u} (Fin (Fintype.card α - (n+1)))) φ y P) ≤ C*(1+hCut+hPoint)

/-- The selected factor admits a nonzero positive degree equation through the
prescribed rational point. -/
def SelectedFactorBad
    {k α : Type u} [Field k] [NumberField k]
    (I : HomogeneousIdeal (homogeneousSubmodule α k)) (x : α → k)
    (hCut : ℝ) (B : ℕ) (C : ℝ) : Prop :=
  ∃ (T : MvPolynomial α k) (d : ℕ) (Z : Scheme.{u}) (j : Z ⟶ Proj I.quotientGrading),
    0 < d ∧ d ≤ B+1 ∧ T.IsHomogeneous d ∧ T.totalDegree ≤ B+1 ∧ T.logHeight ≤ C*(1+hCut) ∧
    IsClosedImmersion j ∧
    Set.range j = (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal T) :
      Set (Proj I.quotientGrading))ᶜ ∧
    Set.range j ≠ Set.univ ∧ T ∉ I.toIdeal ∧ eval x T = 0

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Uniform bounded selection on one actual projective factor. -/
theorem exists_uniform_selectedFactor_good_or_bad
    {k α ι : Type u} [Field k] [NumberField k]
    [Fintype α] [Nonempty α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {n s : ℕ}
    (D : ℕ) (hs : s+(n+1) = Fintype.card α) :
    ∃ B L : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : ι → MvPolynomial α k), (∀ j, ∃ d ≤ D, (F j).IsHomogeneous d) →
      let J := Ideal.span (Set.range F)
      (∀ q ∈ J.minimalPrimes, q.height = s) →
      ∀ (I : HomogeneousIdeal (homogeneousSubmodule α k)), I.toIdeal ∈ J.minimalPrimes →
        ∀ (x : α → k) (hx : ∀ f ∈ I.toIdeal, eval x f = 0), (∃ j, x j ≠ 0) →
      let hCut := ∑ a, (F a).logHeight
      SelectedFactorBad I x hCut B C ∨ SelectedFactorGood (n := n) F I x hx hCut B L C := by
  obtain ⟨B,L,C,hC,h⟩ :=
    exists_degreeCapped_selected_originalProjectiveChart_homogeneous_cut_or_uniform_jets
      (k := k) (α := α) (ι := ι) D hs
  refine ⟨B,L,C,hC,?_⟩
  intro F hF J hPure I hI x hx hx₀ hCut
  have hh := h F hF hPure I hI x hx hx₀
  rcases hh with ⟨T,d,Z,j,hd,hT,hTd,hTH,hj,hr,hproper,hnot,hvan⟩ | hGood
  · exact Or.inl ⟨T,d,Z,j,homogeneous_degree_pos_of_eval_zero_and_not_mem I.toIdeal x hT hnot hvan,
      hd,hT,hTd,hTH,hj,hr,hproper,hnot,hvan⟩
  · refine Or.inr ⟨?_,hGood⟩
    let : I.toIdeal.IsPrime := hI.isPrime
    obtain ⟨M,i,b,hM,hb,hnone,hsucc,hcenter,hfin,hinj,hi,hχ,hρf,hρi,P,hPd,hPs,hP,hE,hδ,_⟩ := hGood
    let g := gradedPolynomialProjection I (fun i j => (M i j : k))
    have hg : g (normalizedProjectionDenominator i 1) ≠ 0 := by
      intro he
      apply hχ.ne_zero
      rw [he,map_zero]
    let χ := coneRationalEvaluation I.toIdeal x hx
    have hc (a : k) : χ (g (MvPolynomial.C a)) = a := by
      change χ ((Ideal.Quotient.mkₐ k I.toIdeal)
        (projectionPullback (fun i j => (M i j : k)) (MvPolynomial.C a))) = a
      simp [projectionPullback, ← MvPolynomial.algebraMap_eq]
    let φ := projectionChartPointAlgHom g i 1 one_ne_zero χ.toRingHom hc hχ
    exact geometricallyIntegral_selected_projection_proj I _ i hg hρf _ φ (by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => hδ j)) hE

/-- In a bounded factor profile, either a coordinate already has a proper
homogeneous cut or every chosen factor has actual good chart data. -/
theorem exists_uniform_selectedFactor_family
    {k α : Type u} {κ : Type*} [Field k] [NumberField k]
    [Fintype α] [Nonempty α] [DecidableEq α] [Fintype κ]
    (ι : κ → Type u) [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (n s D : κ → ℕ) (hs : ∀ i, s i+(n i+1) = Fintype.card α) :
    ∃ (B L : κ → ℕ) (C : κ → ℝ), (∀ i, 0 ≤ C i) ∧
    ∀ (F : ∀ i, ι i → MvPolynomial α k), (∀ i j, ∃ d ≤ D i, (F i j).IsHomogeneous d) →
      let J (i : κ) := Ideal.span (Set.range (F i))
      (∀ i, ∀ q ∈ (J i).minimalPrimes, q.height = s i) →
      ∀ (I : κ → HomogeneousIdeal (homogeneousSubmodule α k)), (∀ i, (I i).toIdeal ∈ (J i).minimalPrimes) →
        ∀ (x : κ → α → k) (hx : ∀ i, ∀ f ∈ (I i).toIdeal, eval (x i) f = 0), (∀ i, ∃ j, x i j ≠ 0) →
      let hCut (i : κ) := ∑ a, (F i a).logHeight
      (∃ i, SelectedFactorBad (I i) (x i) (hCut i) (B i) (C i)) ∨
      (∀ i, SelectedFactorGood (n := n i) (F i) (I i) (x i) (hx i) (hCut i) (B i) (L i) (C i)) := by
  classical
  choose B L C hC h using fun i : κ =>
    exists_uniform_selectedFactor_good_or_bad (k := k) (α := α) (ι := ι i) (D i) (hs i)
  refine ⟨B,L,C,hC,?_⟩
  intro F hF J hPure I hI x hx hx₀ hCut
  by_cases hBad : ∃ i, SelectedFactorBad (I i) (x i) (hCut i) (B i) (C i)
  · exact Or.inl hBad
  · refine Or.inr (fun i => (h i (F i) (hF i) (hPure i) (I i) (hI i) (x i) (hx i) (hx₀ i)).resolve_left ?_)
    exact fun hi => hBad ⟨i,hi⟩

/-- The selected good certificate transfers geometric integrality to any
descended model identified with the canonical Proj over the field. -/
theorem selectedFactorGood_geometricallyIntegral_of_modelIso
    {k α ι : Type u} [Field k] [NumberField k] [Fintype α] {n : ℕ}
    (F : ι → MvPolynomial α k) (I : HomogeneousIdeal (homogeneousSubmodule α k)) (x : α → k)
    (hx : ∀ f ∈ I.toIdeal, eval x f = 0) (hCut : ℝ) (B L : ℕ) (C : ℝ)
    (h : SelectedFactorGood (n := n) F I x hx hCut B L C)
    (X : Over (Spec (CommRingCat.of k))) (e : X ≅ Over.mk (Proj.toSpecCoeff I.quotientGrading)) :
    GeometricallyIntegral X.hom := by
  rw [← Over.w e.hom]
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral e.hom.left _).mpr h.1

#print axioms exists_uniform_selectedFactor_good_or_bad
#print axioms exists_uniform_selectedFactor_family

end GonalityDensity
