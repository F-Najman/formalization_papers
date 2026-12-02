import DensityMordellLangSelectedGoodChartDomain
import DensityMordellLangSelectedFactorCharts
import DensityMordellLangUniformSelectedChartNumericBounds

open MvPolynomial Finset Height AdmissibleAbsValues

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Simultaneous good-chart data on the precise algebras of the original
selected factors, including the common tensor's domain property. -/
theorem exists_selectedGoodChart_family_inputs
    {k : Type u} [Field k] [NumberField k] {m : ℕ}
    (r : Fin m → ℕ) {α ι : Fin m → Type u}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (ι i)]
    (I : ∀ i, HomogeneousIdeal (homogeneousSubmodule (α i) k))
    [∀ i, (I i).toIdeal.IsPrime]
    (F : ∀ i, ι i → MvPolynomial (α i) k) (x : ∀ i, α i → k)
    (hx : ∀ i, ∀ T ∈ (I i).toIdeal, eval (x i) T = 0)
    (dP L : Fin m → ℕ) (C : Fin m → ℝ) :
    let γ (i : Fin m) := ULift.{u} (Fin (Fintype.card (α i) - (r i+1)))
    let cost (i : Fin m) := 1+∑ l, (F i l).logHeight
    (∀ i, SelectedFactorGood (n := r i) (F i) (I i) (x i) (hx i)
      (∑ l, (F i l).logHeight) (dP i) (L i) (C i)) →
    ∃ (M : ∀ i, Fin (r i+1) → α i → ℕ) (j : ∀ i, Fin (r i+1))
      (b : ∀ i, Module.Basis (Option (γ i ⊕ Fin (r i))) k (α i → k)),
    (∀ i l t, M i l t ≤ L i) ∧ (∀ i l t, ∃ d : ℕ, d ≤ L i ∧ b i l t = (d:k)) ∧
    (∀ i, b i none = fun t => (M i (j i) t : k)) ∧
    (∀ i (t : Fin (r i)), b i (some (.inr t)) = fun l => (M i ((j i).succAbove t) l : k)) ∧
    (∀ i, Ideal.span (Set.range (X : α i → MvPolynomial (α i) k)) ≤
      (Ideal.span (Set.range (F i) ∪ Set.range
        (projectionLinearForm (fun j l => (M i j l : k))))).radical) ∧
    let proj i := gradedPolynomialProjection (I i) (fun u l => (M i u l : k))
    let χ i := coneRationalEvaluation (I i).toIdeal (x i) (hx i)
    (∀ i, (proj i).toRingHom.Finite) ∧ (∀ i, Function.Injective (proj i)) ∧
    (∀ i, χ i (proj i (X (j i))) ≠ 0) ∧
    ∃ (hnz : ∀ i, IsUnit (χ i (proj i (normalizedProjectionDenominator (j i) 1)))),
    let rA i := projectionSourceChart (proj i) (j i) 1
    let ρ i := projectionChartCoordinateHom (proj i) (j i) 1 one_ne_zero
    letI : ∀ i, Algebra (MvPolynomial (Fin (r i)) k) (rA i) := fun i => (ρ i).toAlgebra
    letI : ∀ i, Algebra k (rA i) := fun i => ((ρ i).comp MvPolynomial.C).toAlgebra
    let A i := @CommAlgCat.of k _ (rA i) _ ((ρ i).comp MvPolynomial.C).toAlgebra
    letI : ∀ i, Algebra (MvPolynomial (Fin (r i)) k) (A i) := fun i => (ρ i).toAlgebra
    let hconst (i : Fin m) (a : k) : χ i (proj i (MvPolynomial.C a)) = a := by
      change χ i ((Ideal.Quotient.mkₐ k (I i).toIdeal)
        (projectionPullback (fun j l => (M i j l : k)) (MvPolynomial.C a))) = a
      simp [projectionPullback, ← MvPolynomial.algebraMap_eq]
    let φ (i : Fin m) : A i →ₐ[k] k :=
      projectionChartPointAlgHom (proj i) (j i) 1 one_ne_zero (χ i).toRingHom (hconst i) (hnz i)
    let fr i := gradedPolynomialFrame (I i) (b i)
    let yc (i : Fin m) : γ i → A i :=
      projectionChartComplementaryCoordinates (I i).quotientGrading (proj i) (fr i) (j i)
    IsDomain (finFieldTensor k m A) ∧
    ∃ (P : ∀ i, γ i → MvPolynomial (Option (Fin (r i))) k)
      (τ : ∀ i, A i →ₐ[k] MvPowerSeries (Fin (r i)) k)
      (v : ∀ i, A i),
    (∀ i a, (P i a).totalDegree ≤ dP i) ∧
    (∀ i a, (P i a).support.card ≤ 2^((r i+1)*dP i)) ∧
    (∀ i a, aeval (fun l ↦ l.elim (yc i a) (etaleCoordinate (k := k))) (P i a) = 0) ∧
    (∀ i a, φ i (aeval (fun l ↦ l.elim (yc i a) (etaleCoordinate (k := k))) (pderiv none (P i a))) ≠ 0) ∧
    (∀ i, φ i (v i) ≠ 0) ∧
    (∀ i, Algebra.FormallyEtale (MvPolynomial (Fin (r i)) k) (Localization.Away (v i))) ∧
    (∀ i a, MvPowerSeries.constantCoeff (τ i a) = φ i a) ∧
    (∀ i l, τ i (etaleCoordinate (k := k) l : A i) =
      (MvPowerSeries.C (φ i (etaleCoordinate (k := k) l : A i)) : MvPowerSeries (Fin (r i)) k) +
        (MvPowerSeries.X l : MvPowerSeries (Fin (r i)) k)) ∧
    (∀ i, logHeightAff (etaleJetHeightInput (φ i) (yc i) (P i)) ≤
      C i*(Height.logHeight (x i)+cost i)) := by
  classical
  intro γ cost h
  have hh (i : Fin m) := (h i).2
  choose M j b hM hb hb0 hbs hCenter hf hi hχ hnz hρf hρi P hD hS hP hEt hδ τ h0 hX hHeight using hh
  refine ⟨M,j,b,hM,hb,hb0,hbs,hCenter,hf,hi,hχ,hnz,?_⟩
  intro rA ρ A hconst φ fr yc
  letI : ∀ i, Algebra (MvPolynomial (Fin (r i)) k) (rA i) := fun i => (ρ i).toAlgebra
  letI : ∀ i, Algebra k (rA i) := fun i => ((ρ i).comp MvPolynomial.C).toAlgebra
  letI : ∀ i, Algebra (MvPolynomial (Fin (r i)) k) (A i) := fun i => (ρ i).toAlgebra
  let δ (i : Fin m) (a : γ i) : A i := aeval
    (fun l => l.elim (yc i a) (etaleCoordinate (k := k))) (pderiv none (P i a))
  let v (i : Fin m) : A i := ∏ a, δ i a
  have hv (i : Fin m) : φ i (v i) ≠ 0 := by
    change φ i (∏ a, δ i a) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun z _ => hδ i z)
  have hNZ (i : Fin m) : gradedPolynomialProjection (I i) (fun u l => (M i u l : k))
      (normalizedProjectionDenominator (j i) 1) ≠ 0 := fun h =>
        (hnz i).ne_zero (by rw [h,map_zero])
  have hDom : IsDomain (finFieldTensor k m A) :=
    isDomain_selectedGoodChartTensor r I M j hNZ hρf v φ hv hEt
  refine ⟨hDom,P,τ,v,hD,hS,hP,hδ,hv,hEt,h0,hX,?_⟩
  intro i
  exact (hHeight i).trans (by dsimp only [cost]; rw [add_comm (Height.logHeight (x i))])

#print axioms exists_selectedGoodChart_family_inputs

end GonalityDensity
