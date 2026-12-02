import DensityMordellLangDegreeCappedComponentSeparator
import DensityMordellLangPureCutConeDimensions

namespace GonalityDensity

open MvPolynomial Finset

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A pure homogeneous cutting ideal with boundedly many components has a
uniform, actual homogeneous separating equation for any selected component.
When it is the only component there is no competing component to separate. -/
theorem exists_uniform_pure_cut_component_separator
    {k σ ι : Type*} [Field k] [NumberField k] [Fintype σ] [Nonempty σ] [Fintype ι]
    {s r : ℕ} (j : Fin r) (hs : s+r = Fintype.card σ) (D B : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : ι → MvPolynomial σ k), (∀ i, ∃ d ≤ D, (F i).IsHomogeneous d) →
      let I := Ideal.span (Set.range F)
      (∀ q ∈ I.minimalPrimes, q.height = s) → I.minimalPrimes.ncard ≤ B →
      ∀ p ∈ I.minimalPrimes,
        I.minimalPrimes = {p} ∨
          ∃ e ≤ E, 0 < e ∧ ∃ T : MvPolynomial σ k,
            T.IsHomogeneous e ∧ T ≠ 0 ∧ T ∈ p ∧
            (∀ q ∈ I.minimalPrimes, q ≠ p → T ∉ q) ∧
            T.logHeight ≤ C * (1 + ∑ i, (F i).logHeight) := by
  classical
  obtain ⟨E,hE,C,hC,h⟩ := exists_uniform_homogeneous_component_separator_of_degreeCap
    (k := k) (σ := σ) (ι := ι) j D B
  refine ⟨E,hE,C,hC,?_⟩
  intro F hF I hheight hB p hp
  let S : Set (Ideal (MvPolynomial σ k)) := {q | q ∈ I.minimalPrimes ∧ q ≠ p}
  have hS : S ⊆ I.minimalPrimes := fun _ h ↦ h.1
  by_cases hn : S.Nonempty
  · have hSf := I.finite_minimalPrimes_of_isNoetherianRing.subset hS
    letI := hSf.fintype
    let J := Fin (Fintype.card S)
    let e : S ≃ J := Fintype.equivFin S
    obtain ⟨a,ha⟩ := hn
    letI : Nonempty J := ⟨e ⟨a,ha⟩⟩
    let q (i : J) : Ideal (MvPolynomial σ k) := (e.symm i).val
    have hq (i : J) : q i ∈ I.minimalPrimes ∧ q i ≠ p := (e.symm i).property
    letI (i : J) : (q i).IsPrime := (hq i).1.isPrime
    have hJ : Fintype.card J ≤ B := by
      have hh := (Set.ncard_le_ncard hS I.finite_minimalPrimes_of_isNoetherianRing).trans hB
      have hh' : S.ncard = Fintype.card S := by simp [Set.ncard]
      simpa only [J,Fintype.card_fin,hh'] using hh
    have hp' : p.IsPrime := hp.isPrime
    have hdim (a : Ideal (MvPolynomial σ k)) (ha : a ∈ I.minimalPrimes) :
        ringKrullDim (MvPolynomial σ k ⧸ a) = r :=
      letI : a.IsPrime := ha.isPrime
      cone_dimension_of_height a (hheight a ha) hs
    have hdimI := cone_dimension_of_pure_minimalPrimes I p hp hdim
    have hI : I.IsHomogeneous (homogeneousSubmodule σ k) := by
      apply Ideal.homogeneous_span
      rintro _ ⟨i,rfl⟩
      obtain ⟨d,_,hd⟩ := hF i
      exact ⟨d,hd⟩
    have hph := isHomogeneous_minimalPrime_of_homogeneous hI hp
    obtain ⟨d,hd,hpos,T,hT,hT₀,hTp,hTq,hTH⟩ :=
      h F hF hdimI p hp.le hph (hdim p hp) hJ q
        (fun i ↦ ⟨(hq i).1.le, hdim _ (hq i).1, (hq i).2⟩)
    refine Or.inr ⟨d,hd,hpos,T,hT,hT₀,hTp,?_,hTH⟩
    intro b hb hbp
    have hmem : b ∈ S := ⟨hb,hbp⟩
    have hh := hTq (e ⟨b,hmem⟩)
    simpa only [q,Equiv.symm_apply_apply] using hh
  · apply Or.inl
    ext q
    constructor
    · intro hq
      by_contra hnq
      exact hn ⟨q,hq,hnq⟩
    · intro hq
      exact (Set.mem_singleton_iff.mp hq).symm ▸ hp

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_pure_cut_component_separator
