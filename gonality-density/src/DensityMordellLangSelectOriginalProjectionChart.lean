import DensityMordellLangOriginalProjectiveJetOrCut
import DensityMordellLangUniformCenterFreeNormalization
import DensityMordellLangPureCutConeDimensions
import DensityMordellLangBoundedProjectionBasisCompletion

/-! # A bounded normalization chart on the selected projective component -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A nonzero rational representative on the homogeneous component
gives its actual cone evaluation algebra map. -/
noncomputable def coneRationalEvaluation {k α : Type*} [Field k]
    (p : Ideal (MvPolynomial α k)) (x : α → k) (hx : ∀ F ∈ p, eval x F = 0) :
    (MvPolynomial α k ⧸ p) →ₐ[k] k :=
  Ideal.Quotient.liftₐ p (aeval x) (by exact hx)

@[simp] theorem coneRationalEvaluation_X {k α : Type*} [Field k]
    (p : Ideal (MvPolynomial α k)) (x : α → k) (hx : ∀ F ∈ p, eval x F = 0) (a : α) :
    coneRationalEvaluation p x hx (Ideal.Quotient.mk p (X a)) = x a := by
  change aeval x (X a) = x a
  exact aeval_X _ _

/-- The expected common cone dimension of the pure presentation gives a
bounded finite and dominant linear projection for the selected component.
A nonzero point chooses a nonvanishing row, which can be completed using
coordinate vectors to a full bounded frame. -/
theorem exists_selected_original_projection_chart
    {k α ι : Type u} [Field k] [NumberField k]
    [Fintype α] [DecidableEq α] [Fintype ι] {n s : ℕ}
    (d₀ : ι → ℕ) (hs : s+(n+1) = Fintype.card α) :
    ∃ B : ℕ, ∀ (F : ι → MvPolynomial α k), (∀ j, (F j).IsHomogeneous (d₀ j)) →
      let J := Ideal.span (Set.range F)
      (∀ q ∈ J.minimalPrimes, q.height = s) →
      ∀ (I : HomogeneousIdeal (homogeneousSubmodule α k)), I.toIdeal ∈ J.minimalPrimes →
        ∀ (x : α → k) (hx : ∀ f ∈ I.toIdeal, eval x f = 0), (∃ j, x j ≠ 0) →
      let χ := coneRationalEvaluation I.toIdeal x hx
      let m := Fintype.card α - (n+1)
      ∃ (M : Fin (n+1) → α → ℕ) (i : Fin (n+1))
        (b : Module.Basis (Option (Fin m ⊕ Fin n)) k (α → k)),
        (∀ l j, M l j ≤ B) ∧ (∀ l j, ∃ t : ℕ, t ≤ B ∧ b l j = (t:k)) ∧
        b none = (fun j => (M i j : k)) ∧
        (∀ j : Fin n, b (some (.inr j)) = fun l => (M (i.succAbove j) l : k)) ∧
        Ideal.span (Set.range (X : α → MvPolynomial α k)) ≤
          (Ideal.span (Set.range F ∪ Set.range
            (projectionLinearForm (fun i j => (M i j : k))))).radical ∧
        let g := gradedPolynomialProjection I (fun i j => (M i j : k))
        g.toRingHom.Finite ∧ Function.Injective g ∧
        χ (g (X i)) ≠ 0 ∧ IsUnit (χ (g (normalizedProjectionDenominator i 1))) := by
  classical
  obtain ⟨B,hB⟩ :=
    exists_uniform_centerFree_normalization_by_degrees (k := k) (σ := α) d₀ (n+1)
  refine ⟨max 1 B,?_⟩
  intro F hF J hPure I hI x hx hx₀ χ m
  have hJ : J ≠ ⊤ := fun he => hI.isPrime.ne_top (top_le_iff.mp (he ▸ hI.le))
  have hDim (q : Ideal (MvPolynomial α k)) (hq : q ∈ J.minimalPrimes) :
      ringKrullDim (MvPolynomial α k ⧸ q) = n+1 := by
    letI : q.IsPrime := hq.isPrime
    exact cone_dimension_of_height q (hPure q hq) hs
  have hdimJ := cone_dimension_of_pure_minimalPrimes J I.toIdeal hI hDim
  obtain ⟨M,hM,_,_,hcenter⟩ := hB F hF hJ hdimJ
  let g := gradedPolynomialProjection I (fun i j => (M i j : k))
  have hci : idealOfVars α k ≤ (I.toIdeal ⊔ Ideal.span (Set.range
      (projectionLinearForm (fun i j => (M i j : k))))).radical :=
    hcenter.trans (Ideal.radical_mono (sup_le_sup_right hI.le _))
  obtain ⟨hfin,hinj⟩ := finite_injective_projection_of_centerFree I (n+1) (hDim _ hI) M hci
  have hχ₀ : ∃ a : α, χ (Ideal.Quotient.mk I.toIdeal (X a)) ≠ 0 := by
    simpa [χ] using hx₀
  obtain ⟨i,hi⟩ := exists_nonvanishing_row_of_finite_cone_projection I _ hfin χ hχ₀
  have hli := linearIndependent_rows_of_injective_graded_projection I _ hinj
  have hM' (l : Fin (n+1)) (j : α) : M l j ≤ max 1 B := (hM l j).trans (le_max_right ..)
  obtain ⟨b,hb₀,hbs,hb⟩ :=
    exists_projection_basis_completion_at_fin M (le_max_left 1 B) hM' hli i
  have hcenter' : Ideal.span (Set.range (X : α → MvPolynomial α k)) ≤
      (Ideal.span (Set.range F ∪ Set.range
        (projectionLinearForm (fun i j => (M i j : k))))).radical := by
    simpa only [Ideal.span_union] using hcenter 
  refine ⟨M,i,b,hM',hb,hb₀,hbs,hcenter',hfin,hinj,hi,?_⟩
  apply isUnit_iff_ne_zero.mpr
  simpa [normalizedProjectionDenominator] using hi

/-- The selected projective chart point lies on a homogeneous equation
exactly when evaluation of that equation on its cone representative is zero. -/
theorem chartPoint_mem_homogeneous_zero_iff
    {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (H : ℕ → Submodule k R) [GradedAlgebra H] {f : R}
    (hf : f ∈ H 1) (χ : R →+* k) (hu : IsUnit (χ f))
    {a : R} {d : ℕ} (ha : a ∈ H d) :
    Proj.awayι H f hf Nat.one_pos
       (PrimeSpectrum.comap (Away.lift H χ hu) (IsLocalRing.closedPoint k)) ∉
       Proj.basicOpen H a ↔ χ a = 0 := by
  let p := PrimeSpectrum.comap (Away.lift H χ hu) (IsLocalRing.closedPoint k)
  let π := Proj.awayι H f hf Nat.one_pos
  have hp : π p ∈ Proj.basicOpen H f := by
    rw [← Proj.opensRange_awayι H f hf Nat.one_pos]
    exact ⟨p,rfl⟩
  have hap : a*f ∈ H (d+1) := SetLike.GradedMul.mul_mem ha hf
  have hpre := Proj.awayι_preimage_basicOpen (𝒜 := H) hf Nat.one_pos hap (Nat.succ_pos d)
  have he :
      π p ∈ Proj.basicOpen H a ↔
        p ∈ PrimeSpectrum.basicOpen (Away.isLocalizationElem hf hap) := by
    rw [← hpre]
    change π p ∈ Proj.basicOpen H a ↔ π p ∈ Proj.basicOpen H (a*f)
    rw [Proj.basicOpen_mul]
    exact ⟨fun h => ⟨h,hp⟩,fun h => h.1⟩
  rw [← not_iff_not,not_not,he]
  change ¬ (Away.lift H χ hu (Away.isLocalizationElem hf hap) ∈ (IsLocalRing.maximalIdeal k))
    ↔ χ a ≠ 0
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]
  simp only [Away.isLocalizationElem,pow_one,Away.lift_mk,map_mul]
  have h₁ : χ f ≠ 0 := hu.ne_zero
  have h₂ : (↑((hu.unit ^ (d+1))⁻¹) : k) ≠ 0 := Units.ne_zero _
  simp [mul_ne_zero_iff,h₁,h₂]

#print axioms exists_selected_original_projection_chart
#print axioms chartPoint_mem_homogeneous_zero_iff

end GonalityDensity
