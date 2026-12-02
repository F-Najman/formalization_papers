import DensityMordellLangSelectedChartExactInputs

open MvPolynomial Finset Height
namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Bounded exact multiplication relations on the selected charts in all factors,
with constants chosen uniformly from the frame and cutting degree budgets. -/
theorem exists_selectedChart_matrix_family
    {k : Type u} [Field k] [NumberField k] {m : ℕ}
    (r : Fin (m+1) → ℕ) (α γ ι : Fin (m+1) → Type u)
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (B D : ℕ) :
    ∃ B₀ E₀ C₀ : ℕ, 1 ≤ C₀ ∧ ∃ A₀ : ℝ, 0 ≤ A₀ ∧
    ∀ (I : ∀ i, HomogeneousIdeal (homogeneousSubmodule (α i) k))
      [∀ i, IsDomain (MvPolynomial (α i) k ⧸ (I i).toIdeal)]
      (M : ∀ i, Fin (r i+1) → α i → ℕ) (q : ∀ i, Fin (r i+1))
      (b : ∀ i, Module.Basis (Option (γ i ⊕ Fin (r i))) k (α i → k)),
    (∀ i l j, ∃ t : ℕ, t ≤ B ∧ b i l j = (t:k)) →
    (∀ i, b i none = fun j => (M i (q i) j : k)) →
    (∀ i (j : Fin (r i)), b i (some (.inr j)) = fun l => (M i ((q i).succAbove j) l : k)) →
    ∀ (F : ∀ i, ι i → MvPolynomial (α i) k),
    (∀ i l, ∃ d ≤ D, (F i l).IsHomogeneous d) →
    (∀ i l, F i l ∈ (I i).toIdeal) →
    (∀ i, Ideal.span (Set.range (X : α i → MvPolynomial (α i) k)) ≤
      (Ideal.span (Set.range (F i) ∪ Set.range
        (projectionLinearForm (fun j l => (M i j l : k))))).radical) →
    let g i := gradedPolynomialProjection (I i) (fun j l => (M i j l : k))
    (∀ i, Function.Injective (g i)) →
    let p i := gradedPolynomialFrame (I i) (b i)
    let A i := projectionSourceChart (g i) (q i) 1
    let ρ i := projectionChartCoordinateHom (g i) (q i) 1 one_ne_zero
    letI : ∀ i, Algebra (MvPolynomial (Fin (r i)) k) (A i) := fun i => (ρ i).toAlgebra
    letI : ∀ i, Algebra k (A i) := fun i => ((ρ i).comp MvPolynomial.C).toAlgebra
    let y i := projectionChartComplementaryCoordinates (I i).quotientGrading (g i) (p i) (q i)
    let x i := fun l => projectionChartReadCone (g i) (q i) 1 (p i (X l))
    ∃ (N E : Fin (m+1) → ℕ),
      let J i := criticalLowMonomials (γ i) (N i)
      let V i := Option (γ i × J i × J i) × weightedAuxiliaryBox (fun _ : Fin (r i) => E i)
      let u (i : Fin (m+1)) (l : J i) : A i := aeval (y i) (monomial l.val 1)
      ∃ (j₀ : ∀ i, J i) (δ : ∀ i, MvPolynomial (Fin (r i)) k)
        (T : ∀ i, Option (γ i ⊕ Fin (r i)) → Matrix (J i) (J i) (MvPolynomial (Fin (r i)) k))
        (v : ∀ i, V i → k) (S : Fin (m+1) → ℕ),
      (∀ i, u i (j₀ i) = 1) ∧ (∀ i, δ i ≠ 0) ∧ Fintype.card (∀ i, J i) ≤ B₀ ∧
      (∀ i l j, ρ i (δ i) * (x i l * u i j) = ∑ t, ρ i (T i l t j) * u i t) ∧
      (∀ i l a b t, (T i l a b).degreeOf t ≤ E₀) ∧
      (∀ i l a b t, (T i l a b).coeff t = 0 ∨ ∃ e, (T i l a b).coeff t = v i e) ∧
      (∀ i l a b, (T i l a b).support.card ≤ S i) ∧
      (∀ i, Fintype.card (J i) * S i ≤ C₀) ∧
      (∀ i, logHeightAff (v i) ≤ A₀ * (1+∑ l, (F i l).logHeight)) := by
  classical
  choose bmax emax smax cmax hcmax h using fun i : Fin (m+1) =>
    exists_degreeCapped_originalProjectiveChart_multiplication_lifts
      (k := k) (σ := γ i) (ι := ι i) (α := α i) (n := r i) B D
  refine ⟨∏ i, bmax i, univ.sup emax, max 1 (univ.sup (fun i => bmax i * smax i)),
    le_max_left _ _, ∑ i, cmax i, sum_nonneg (fun i _ => hcmax i), ?_⟩
  intro I _ M q b hb hzero hsucc F hF hFI hCenter g hg p A ρ y x
  have hh (i : Fin (m+1)) := h i (I i) (fun j l => (M i j l : k)) (q i) (b i)
    (hb i) (hzero i) (hsucc i) (F i) (hF i) (hFI i) (hCenter i) (hg i)
  choose N E hrank j₀ δ T v hu hδ hT hTD hTS hTV hV using hh
  refine ⟨N,E,j₀,δ,T,v,smax,hu,hδ,?_,hT,?_,hTV,hTS,?_,?_⟩
  · rw [Fintype.card_pi]
    exact Finset.prod_le_prod' (fun i _ => hrank i)
  · intro i l a b t
    exact (hTD i l a b t).trans (Finset.le_sup (f := emax) (mem_univ i))
  · intro i
    exact ((Nat.mul_le_mul_right (smax i) (hrank i)).trans
      (Finset.le_sup (f := fun i => bmax i * smax i) (mem_univ i))).trans (le_max_right _ _)
  · intro i
    exact (hV i).trans (mul_le_mul_of_nonneg_right
      (single_le_sum (f := cmax) (fun j _ => hcmax j) (mem_univ i))
      (by have := sum_nonneg (fun l (_ : l ∈ (univ : Finset (ι i))) =>
            MvPolynomial.logHeight_nonneg (F i l)); positivity))

#print axioms exists_selectedChart_matrix_family

end GonalityDensity
