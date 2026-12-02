import DensityMordellLangTerminalProjectiveHeight
import DensityMordellLangActualProjectiveHeight
import DensityMordellLangProjectiveZeroLocus

/-! # The terminal height bound on the actual abelian projective embedding -/

open AlgebraicGeometry CategoryTheory MvPolynomial Finset Height TauCeti
namespace GonalityDensity

universe u

/-- The arithmetic terminal point estimate is independent of the labelling
of the homogeneous coordinates. Minimal primes are transported by the
polynomial-ring isomorphism, so redundant cutting equations are allowed. -/
theorem exists_height_bound_for_terminal_point_of_equiv
    {k σ ι : Type*} [Field k] [NumberField k] [Fintype σ] [Fintype ι]
    {s : ℕ} (e : Fin (s+1) ≃ σ) (D : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : ι → MvPolynomial σ k),
      (∀ j, ∃ d ≤ D, (F j).IsHomogeneous d) →
      (∀ p ∈ (Ideal.span (Set.range F)).minimalPrimes, (s : ℕ∞) ≤ p.height) →
      ∀ x : σ → k, x ≠ 0 → (∀ j, aeval x (F j) = 0) →
      Height.logHeight x ≤ B*(1 + ∑ j, (F j).logHeight) := by
  classical
  obtain ⟨B,hB,h⟩ := exists_height_bound_for_terminal_projective_point k ι s D
  refine ⟨B,hB,fun F hF hp x hx hv ↦ ?_⟩
  let F' (j : ι) := rename e.symm (F j)
  let E := (renameEquiv k e.symm).toRingEquiv
  let I := Ideal.span (Set.range F)
  have he : Ideal.span (Set.range F') = I.map E.toRingHom := by
    rw [Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    rfl
  have hk : RingHom.ker E.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp E.injective
  have hp' : ∀ p ∈ (Ideal.span (Set.range F')).minimalPrimes, (s : ℕ∞) ≤ p.height := by
    rw [he,Ideal.minimalPrimes_map_of_surjective (f:=E.toRingHom) E.surjective,hk,sup_bot_eq]
    rintro _ ⟨p,hp₀,rfl⟩
    exact (hp p hp₀).trans_eq (E.height_map p).symm
  choose d hd hD using hF
  have hne : x ∘ e ≠ 0 := by
    intro hz
    exact hx (funext fun j ↦ by simpa [Function.comp_def] using congrFun hz (e.symm j))
  have hh := h F' d (fun j ↦ (hD j).rename_isHomogeneous) hd hp' (x ∘ e) hne
    (fun j ↦ by simpa [F',aeval_rename,Function.comp_def] using hv j)
  simpa only [Height.logHeight_comp_equiv,F',MvPolynomial.logHeight_rename _ e.symm.injective] using hh

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type u} [Field k] [Fintype σ]

omit [Fintype σ] in
/-- Every equation in the selected homogeneous generic prime vanishes at
the actual rational representative of a point on the factor. -/
theorem projectiveFactor_equations_vanish_at_point
    (p : ProjectiveSpectrum (homogeneousSubmodule σ k)) (x : σ → k) (hx : x ≠ 0)
    (h : polynomialProjectivePointOver (k:=k) x hx (IsLocalRing.closedPoint k) ∈ closure {p}) :
    ∀ f ∈ p.asHomogeneousIdeal.toIdeal, aeval x f = 0 := by
  apply (mem_polynomialZeroLocus_iff_mem_projectiveZeroLocus p.asHomogeneousIdeal x hx).mpr
  exact (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mpr h

end GonalityDensity

#print axioms GonalityDensity.exists_height_bound_for_terminal_point_of_equiv
#print axioms GonalityDensity.projectiveFactor_equations_vanish_at_point
