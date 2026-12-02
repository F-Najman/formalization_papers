import TauCeti.RingTheory.Spectrum.Prime.Grauert

/-! # A genuine kernel vector surviving reduction in Grauert's theorem -/

open TensorProduct Module LinearMap

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

private theorem injective_quotient_zero_range {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (a : M →ₗ[R] N) (ha : a = 0) :
    Function.Injective (LinearMap.range a).mkQ := by
  apply (LinearMap.ker_eq_bot).mp
  simp [ha]

/-- When the dimensions of the kernels of a matrix are constant and positive on the
fibres of a reduced ring, a vector in the actual kernel survives on each chosen fibre.
This is the degree-zero case of the canonical algebraic Grauert comparison. -/
theorem exists_nonzero_kernel_vector_on_fibre_of_constant_finrank
    {R M N : Type u} [CommRing R] [IsReduced R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Finite R N] [Module.Projective R N]
    (d : M →ₗ[R] N) (n : ℕ) (hn : 0 < n)
    (h : ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
      (LinearMap.ker (d.baseChange p.asIdeal.ResidueField)) = n)
    (p : PrimeSpectrum R) :
    ∃ x : LinearMap.ker d, (1 : p.asIdeal.ResidueField) ⊗ₜ[R] (x : M) ≠ 0 := by
  let a : R →ₗ[R] M := 0
  let κ := p.asIdeal.ResidueField
  let BC := LinearMap.homologyBaseChange κ a d
  let Hfib := (LinearMap.ker (d.baseChange κ)).map (LinearMap.range (a.baseChange κ)).mkQ
  have hA : d ∘ₗ a = 0 := by simp [a]
  have hInj (q : PrimeSpectrum R) :
      Function.Injective (LinearMap.range (a.baseChange q.asIdeal.ResidueField)).mkQ :=
    injective_quotient_zero_range _ (by simp [a])
  have hDim (q : PrimeSpectrum R) : Module.finrank q.asIdeal.ResidueField
      ((LinearMap.ker (d.baseChange q.asIdeal.ResidueField)).map
        (LinearMap.range (a.baseChange q.asIdeal.ResidueField)).mkQ) = n :=
    ((Submodule.equivMapOfInjective _ (hInj q) _).finrank_eq.symm.trans (h q))
  have hLoc : IsLocallyConstant fun q : PrimeSpectrum R ↦ Module.finrank q.asIdeal.ResidueField
      ((LinearMap.ker (d.baseChange q.asIdeal.ResidueField)).map
        (LinearMap.range (a.baseChange q.asIdeal.ResidueField)).mkQ) := by
    simp only [hDim]
    exact IsLocallyConstant.const (X := PrimeSpectrum R) n
  have hSurj : Function.Surjective BC :=
    (LinearMap.homologyBaseChange_bijective_of_isLocallyConstant_finrank_fiber_homology κ hA hLoc).surjective
  by_contra hc
  push Not at hc
  have hZero (z : κ ⊗[R] (LinearMap.ker d).map (LinearMap.range a).mkQ) : BC z = 0 := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, hu, hv, add_zero]
    | tmul c y =>
      obtain ⟨t, ht, hy⟩ := y.property
      have htr : c ⊗ₜ[R] t = 0 := by
        calc
          c ⊗ₜ[R] t = c • ((1 : κ) ⊗ₜ[R] t) := by simp [smul_tmul', smul_eq_mul]
          _ = 0 := by rw [hc ⟨t, ht⟩, smul_zero]
      apply Subtype.ext
      change (LinearMap.homologyBaseChange κ a d (c ⊗ₜ[R] y) :
        (κ ⊗[R] M) ⧸ LinearMap.range (a.baseChange κ)) = 0
      rw [LinearMap.coe_homologyBaseChange_tmul, ← hy]
      exact (LinearMap.cokernelBaseChangeEquiv_tmul a c t).trans
        ((congrArg (fun z : κ ⊗[R] M ↦ (LinearMap.range (a.baseChange κ)).mkQ z) htr).trans (map_zero _))
  have hSub : Subsingleton Hfib := ⟨fun y z ↦ by
    obtain ⟨x, rfl⟩ := hSurj y
    obtain ⟨w, rfl⟩ := hSurj z
    rw [hZero x, hZero w]⟩
  let : Subsingleton Hfib := hSub
  have hT : Module.finrank κ Hfib = 0 := Module.finrank_zero_of_subsingleton
  exact hn.ne' ((hDim p).symm.trans hT)

#print axioms exists_nonzero_kernel_vector_on_fibre_of_constant_finrank

end
end GonalityDensity
