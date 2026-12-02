import DensityMordellLangUniversalProjectionOpens

namespace GonalityDensity

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ ι : Type*} [Field k] [Fintype σ] [Fintype ι]

theorem exists_uniform_centerFree_normalization_by_degrees [CharZero k]
    (d : ι → ℕ) (n : ℕ) :
    ∃ B : ℕ, ∀ f : ι → MvPolynomial σ k, (∀ i, (f i).IsHomogeneous (d i)) →
      let I := Ideal.span (Set.range f)
      I ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g ∧
          idealOfVars σ k ≤ (I ⊔ Ideal.span (Set.range
            (projectionLinearForm (fun i j ↦ (M i j : k))))).radical := by
  classical
  let F := universalHomogeneousEquation (k := k) (σ := σ) d
  obtain ⟨B,hB⟩ := exists_uniform_centerFree_projection (α := Fin n) F d
    (universalHomogeneousEquation_homogeneous d)
  refine ⟨B, ?_⟩
  intro f hf I hI hdim
  let c (im : universalHomogeneousParameter σ d) : k := (f im.1).coeff im.2.val
  have he : (fun i ↦ (F i).map (MvPolynomial.eval c)) = f :=
    funext (universalHomogeneousEquation_specialize d f hf)
  have hc := hB c
  simp only [centerFamilyIdeal, he] at hc
  let J : HomogeneousIdeal (homogeneousSubmodule σ k) := ⟨I, by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨d i, hf i⟩⟩
  obtain ⟨M,hM,hcenter⟩ := hc (exists_centerFree_of_polynomial_cone_dimension J hI n hdim)
  obtain ⟨hfin,hinj⟩ := finite_injective_projection_of_centerFree J n hdim M hcenter
  exact ⟨M,hM,hfin,hinj,hcenter⟩

/-- A common degree cap suffices, even when the degrees of the individual
equations vary between specializations. -/
theorem exists_uniform_centerFree_normalization_by_degree_cap [CharZero k]
    (D n : ℕ) :
    ∃ B : ℕ, ∀ f : ι → MvPolynomial σ k,
      (∀ i, ∃ d ≤ D, (f i).IsHomogeneous d) →
      let I := Ideal.span (Set.range f)
      I ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g ∧
          idealOfVars σ k ≤ (I ⊔ Ideal.span (Set.range
            (projectionLinearForm (fun i j ↦ (M i j : k))))).radical := by
  classical
  choose B hB using fun d : ι → Fin (D+1) ↦
    exists_uniform_centerFree_normalization_by_degrees (k := k) (σ := σ) (fun i ↦ (d i : ℕ)) n
  refine ⟨Finset.univ.sup B, ?_⟩
  intro f hf I hI hdim
  choose d hd hh using hf
  let e (i : ι) : Fin (D+1) := ⟨d i, Nat.lt_succ_iff.mpr (hd i)⟩
  obtain ⟨M,hM,hfin,hinj,hcenter⟩ := hB e f hh hI hdim
  exact ⟨M, fun i j ↦ (hM i j).trans (Finset.le_sup (f := B) (Finset.mem_univ e)), hfin,hinj,hcenter⟩

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_centerFree_normalization_by_degree_cap
