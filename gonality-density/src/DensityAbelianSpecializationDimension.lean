import TauCeti.AlgebraicGeometry.AbelianVariety.Product

/-! # Positive dimension of an abelian parameter and its field extensions -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] (A : AbelianVariety k)

/-- Field extension preserves the dimension of the actual abelian variety. -/
theorem abelianVariety_dim_baseChange (K : Type u) [Field K] [Algebra k K] :
    (A.baseChange K).dim = A.dim := by
  have hdim : SmoothOfRelativeDimension (Module.finrank k A.TangentSpace)
      (A.baseChange K).toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (Module.finrank k A.TangentSpace)
      (pullback.snd A.toOver.hom (Spec.algebraMap k K)))
  exact (topologicalKrullDim_eq_of_smoothOfRelativeDimension (A.baseChange K).toOver.hom).trans
    (AbelianVariety.finrank_tangentSpace_eq_dim A)

/-- A positive-dimensional abelian variety is smooth in a positive relative dimension. -/
theorem exists_smoothOfRelativeDimension_succ_of_abelian_dim_pos (h : 0 < A.dim) :
    ∃ m : ℕ, SmoothOfRelativeDimension (m + 1) A.toOver.hom := by
  have hn : 0 < Module.finrank k A.TangentSpace := by
    rw [← AbelianVariety.finrank_tangentSpace_eq_dim A] at h
    exact_mod_cast h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨m, ?_⟩
  rw [← Nat.succ_eq_add_one, ← hm]
  infer_instance

#print axioms abelianVariety_dim_baseChange
#print axioms exists_smoothOfRelativeDimension_succ_of_abelian_dim_pos

end
end GonalityDensity
