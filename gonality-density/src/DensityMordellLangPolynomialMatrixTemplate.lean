import DensityMordellLangUniversalProjectionRelationHeight
import DensityMordellLangScaledFibrePivotHeight

namespace GonalityDensity

open MvPolynomial Finset Height

/-- A fixed polynomial operation on arrays of degree-capped polynomials
has uniformly bounded output degrees and joint coefficient heights
linear in the input coefficient height. -/
theorem exists_uniform_height_of_natural_polynomial_family
    {k τ I O : Type*} [Field k] [NumberField k] [Finite τ]
    [Fintype I] [Fintype O] (D : ℕ)
    (F : ∀ R : Type _, [CommRing R] → (I → MvPolynomial τ R) → O → MvPolynomial τ R)
    (hF : ∀ {R S : Type _} [CommRing R] [CommRing S] (f : R →+* S)
      (g : I → MvPolynomial τ R) (o : O),
      map f (F R g o) = F S (fun i ↦ map f (g i)) o) :
    ∃ (B : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (g : I → MvPolynomial τ k), (∀ i, (g i).totalDegree ≤ D) →
      (∀ o, (F k g o).totalDegree ≤ B) ∧
        ∀ {U : Type*} [Finite U] (q : U → O) (a : U → τ →₀ ℕ),
          Height.logHeightAff (fun u ↦ (F k g (q u)).coeff (a u)) ≤ C₀ + C₁ *
            Height.logHeightAff (fun b : I × criticalLowMonomials τ D ↦ (g b.1).coeff b.2.val) := by
  classical
  let L := criticalLowMonomials τ D
  let e : I × L ≃ Fin (Fintype.card (I × L)) := Fintype.equivFin _
  let V := MvPolynomial (Fin (Fintype.card (I × L))) k
  let T (i : I) : MvPolynomial τ V := ∑ a : L, monomial a.val (X (e (i,a)))
  let S := F V T
  obtain ⟨C₀,C₁,h₀,h₁,h⟩ := exists_uniform_height_of_polynomialSpecialization S
  refine ⟨∑ o, (S o).totalDegree,C₀,C₁,h₀,h₁,?_⟩
  intro g hg
  let c (b : I × L) := (g b.1).coeff b.2.val
  let f : V →+* k := MvPolynomial.eval (c ∘ e.symm)
  have he (i : I) : map f (T i) = g i := by
    have hs : (g i).support ⊆ L := fun e he ↦
      (mem_criticalLowMonomials D e).2 ((le_totalDegree he).trans (hg i))
    rw [show T i = _ from rfl, map_sum]
    simp only [map_monomial]
    have heval (a : L) : f (X (e (i,a))) = (g i).coeff a.val := by
      change eval (c ∘ e.symm) (X (e (i,a))) = _
      rw [eval_X, Function.comp_apply, Equiv.symm_apply_apply]
    simp_rw [heval]
    rw [show (univ : Finset L) = L.attach by ext; simp]
    calc
      _ = ∑ e ∈ L, monomial e ((g i).coeff e) := sum_attach _ _
      _ = ∑ e ∈ (g i).support, monomial e ((g i).coeff e) :=
        (sum_subset hs fun e _ hn ↦ by simp [notMem_support_iff.mp hn]).symm
      _ = g i := support_sum_monomial_coeff _
  have hS (o : O) : map f (S o) = F k g o := by
    rw [show S o = F V T o from rfl, hF]
    exact congrArg (fun z ↦ F k z o) (funext he)
  refine ⟨fun o ↦ ?_,?_⟩
  · rw [← hS]
    exact (show (map f (S o)).totalDegree ≤ (S o).totalDegree by
      exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans (single_le_sum (f := fun o ↦ (S o).totalDegree) (fun _ _ ↦ Nat.zero_le _) (mem_univ o))
  · intro U _ q a
    simp_rw [← hS]
    exact ((h (c ∘ e.symm)).2 q a).trans (by gcongr; exact Height.logHeightAff_comp_le _ _)

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_height_of_natural_polynomial_family
