import DensityMordellLangUniformHomogeneousComponentSeparator

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A common degree and height budget for every tuple of homogeneous cuts
with bounded degrees and a bounded family of competing components. -/
theorem exists_uniform_homogeneous_component_separator_of_degreeCap
    {k σ ι : Type*} [Field k] [NumberField k] [Fintype σ] [Nonempty σ] [Fintype ι]
    {r : ℕ} (j : Fin r) (D B : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : ι → MvPolynomial σ k), (∀ i, ∃ d ≤ D, (F i).IsHomogeneous d) →
      let I := Ideal.span (Set.range F)
      ringKrullDim (MvPolynomial σ k ⧸ I) = r →
      ∀ (p : Ideal (MvPolynomial σ k)) [p.IsPrime],
        I ≤ p → p.IsHomogeneous (homogeneousSubmodule σ k) →
        ringKrullDim (MvPolynomial σ k ⧸ p) = r →
        ∀ {J : Type} [Fintype J] [Nonempty J], Fintype.card J ≤ B →
        ∀ (q : J → Ideal (MvPolynomial σ k)) [∀ t, (q t).IsPrime],
          (∀ t, I ≤ q t ∧ ringKrullDim (MvPolynomial σ k ⧸ q t) = r ∧ q t ≠ p) →
          ∃ e ≤ E, 0 < e ∧ ∃ T : MvPolynomial σ k, T.IsHomogeneous e ∧ T ≠ 0 ∧ T ∈ p ∧ (∀ t, T ∉ q t) ∧
            T.logHeight ≤ C * (1 + ∑ i, (F i).logHeight) := by
  classical
  choose e he C hC h using fun d : ι → Fin (D+1) ↦
    exists_uniform_homogeneous_component_separator (k := k) (σ := σ) (ι := ι) j
      (fun i ↦ (d i).val) D (fun i ↦ Nat.le_of_lt_succ (d i).isLt) B
  let E := max 1 (Finset.univ.sup e)
  let A := ∑ d, C d
  refine ⟨E, (Nat.zero_lt_one.trans_le (le_max_left _ _)), A,
    Finset.sum_nonneg (fun d _ ↦ hC d),?_⟩
  intro F hF I hdim p _ hp hph hpdim J _ _ hJ q _ hq
  choose d hd hh using hF
  let a (i : ι) : Fin (D+1) := ⟨d i, Nat.lt_succ_iff.mpr (hd i)⟩
  obtain ⟨T,hT,hT₀,hTp,hTq,hTH⟩ := h a F hh hdim p hp hph hpdim hJ q hq
  refine ⟨e a,(Finset.le_sup (f := e) (mem_univ a)).trans (le_max_right _ _),he a,T,hT,hT₀,hTp,hTq,?_⟩
  exact hTH.trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := C) (fun d _ ↦ hC d) (mem_univ a))
    (by have h : 0 ≤ ∑ i, (F i).logHeight := Finset.sum_nonneg
          (fun _ _ ↦ MvPolynomial.logHeight_nonneg _)
        positivity))

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_homogeneous_component_separator_of_degreeCap
