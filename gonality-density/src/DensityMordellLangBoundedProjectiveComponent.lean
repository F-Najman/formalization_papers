import DensityMordellLangUniformPurePresentationCut
import DensityMordellLangProjectiveZeroLocus

/-! # Selection of a genuine projective component through the rational point -/

namespace GonalityDensity

open AlgebraicGeometry MvPolynomial Finset Height
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A bounded cut specified at a projective generic point yields a new
projective generic point strictly specializing it and containing the
prescribed point in its closure. Its cone prime is minimal over both the
prescribed cut of the selected component and the full new presentation. -/
theorem exists_uniform_projective_component_through {k σ ι : Type*}
    [Field k] [NumberField k] [Fintype σ] [Nonempty σ] [Fintype ι]
    {s r : ℕ} (j : Fin r) (hs : s+r = Fintype.card σ) (D L : ℕ) :
    ∃ V : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ F : ι → MvPolynomial σ k, (∀ i, ∃ d ≤ D, (F i).IsHomogeneous d) →
      let I := Ideal.span (Set.range F)
      (∀ q ∈ I.minimalPrimes, q.height = s) →
      ∀ z x : ProjectiveSpectrum (homogeneousSubmodule σ k), x ∈ closure {z} →
      let p := z.asHomogeneousIdeal.toIdeal
      p ∈ I.minimalPrimes → ∀ (Q : MvPolynomial σ k) (d : ℕ), 0 < d → d ≤ L →
      Q.IsHomogeneous d → Q ∉ p → Q ∈ x.asHomogeneousIdeal →
      ∃ g ≤ V, 0 < g ∧ ∃ G : MvPolynomial σ k, G.IsHomogeneous g ∧
        G.logHeight ≤ K*(1 + Q.logHeight + ∑ i, (F i).logHeight) ∧
        (∀ q ∈ I.minimalPrimes, G ∉ q) ∧
        (∀ a ∈ (I ⊔ Ideal.span {G}).minimalPrimes, a.height = s+1) ∧
        ∃ y : ProjectiveSpectrum (homogeneousSubmodule σ k),
          closure {y} ⊂ closure {z} ∧ x ∈ closure {y} ∧
          y.asHomogeneousIdeal.toIdeal ∈ (p ⊔ Ideal.span {Q}).minimalPrimes ∧
          y.asHomogeneousIdeal.toIdeal ∈ (I ⊔ Ideal.span {G}).minimalPrimes ∧
          y.asHomogeneousIdeal.toIdeal.height = s+1 := by
  obtain ⟨V,K,hK,h⟩ := exists_uniform_pure_presentation_cut (k:=k) (σ:=σ) (ι:=ι) j hs D L
  refine ⟨V,K,hK,?_⟩
  intro F hF I hh z x hzx p hp Q d hd hdL hQ hQp hQx
  obtain ⟨g,hg,hg₀,G,hG,hGH,ha,hm,hheight,hMin⟩ := h F hF hh p hp Q d hd hdL hQ hQp
  have hx : p ≤ x.asHomogeneousIdeal.toIdeal := (ProjectiveSpectrum.le_iff_mem_closure _ z x).mpr hzx
  have hGx := (hm x.asHomogeneousIdeal.toIdeal hx).mpr hQx
  obtain ⟨a,hap,haI,hpa,hax,hah,_⟩ := exists_pure_cut_component_through I p x.asHomogeneousIdeal.toIdeal
    hp hx hh G ha hGx
  have hJ : (I ⊔ Ideal.span {G}).IsHomogeneous (homogeneousSubmodule σ k) := by
    rw [show I ⊔ Ideal.span {G} = Ideal.span (Set.range F ∪ {G}) by rw [Ideal.span_union]]
    apply Ideal.homogeneous_span
    rintro _ (⟨i,rfl⟩ | he)
    · obtain ⟨t,_,ht⟩ := hF i
      exact ⟨t,ht⟩
    · exact Set.mem_singleton_iff.mp he ▸ ⟨g,hG⟩
  let b : HomogeneousIdeal (homogeneousSubmodule σ k) :=
    ⟨a,isHomogeneous_minimalPrime_of_homogeneous hJ haI⟩
  let y : ProjectiveSpectrum (homogeneousSubmodule σ k) :=
    ⟨b,haI.isPrime,fun he ↦ x.not_irrelevant_le (he.trans (show b ≤ x.asHomogeneousIdeal from hax))⟩
  have hzy : z < y := hpa
  have hyx : y ≤ x := hax
  have hcl : y ∈ closure {z} := (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp hzy.le
  have hcl' : closure {y} ⊆ closure {z} := closure_minimal (Set.singleton_subset_iff.mpr hcl) isClosed_closure
  have hstrict : closure {y} ⊂ closure {z} := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hcl',fun he ↦ ?_⟩
    have hz : z ∈ closure {y} := he.symm ▸ subset_closure (Set.mem_singleton z)
    exact hzy.not_ge ((ProjectiveSpectrum.le_iff_mem_closure _ _ _).mpr hz)
  exact ⟨g,hg,hg₀,G,hG,hGH,ha,hheight,y,hstrict,(ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp hyx,
    hMin ▸ hap,haI,hah⟩

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_projective_component_through
