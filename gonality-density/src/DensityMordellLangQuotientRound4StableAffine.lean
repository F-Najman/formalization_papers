import DensityMordellLangQuotientRound4StableOpen
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ProjectiveNorm

/-!
# Affine stable opens of finite relations over principal opens

The determinant norm cuts out the stable interior of a principal open
on which the first projection of the relation is finite flat.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A principal open over which the first projection is finite flat has an
affine stable interior. -/
theorem isAffineOpen_relationStableInterior_basicOpen
    {X R : Scheme.{u}} [IsAffine X] (p₁ p₂ : R ⟶ X)
    (r : Γ(X, ⊤)) [IsFinite (p₁ ∣_ X.basicOpen r)]
    [Flat (p₁ ∣_ X.basicOpen r)] [LocallyOfFinitePresentation (p₁ ∣_ X.basicOpen r)] :
    IsAffineOpen (relationStableInterior p₁ p₂ (X.basicOpen r)) := by
  let U := X.basicOpen r
  let f := p₁ ∣_ U
  let g := (p₁ ⁻¹ᵁ U).ι ≫ p₂
  have : IsAffine U := (isAffineOpen_top X).basicOpen r
  let A : U.toScheme.affineOpens := ⟨⊤, isAffineOpen_top U⟩
  have hA : IsAffineOpen (⊤ : U.toScheme.Opens) := A.property
  have hProj := f.projective_app A
  let := (f.app (⊤ : U.toScheme.Opens)).hom.toAlgebra
  let : Module.Finite Γ(U, ⊤) Γ(p₁ ⁻¹ᵁ U, f ⁻¹ᵁ ⊤) := f.finite_app _ hA
  let : Module.Projective Γ(U, ⊤) Γ(p₁ ⁻¹ᵁ U, f ⁻¹ᵁ ⊤) := hProj
  let s : Γ(p₁ ⁻¹ᵁ U, f ⁻¹ᵁ ⊤) := g.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp) r
  let N : Γ(U, ⊤) := Algebra.projectiveNorm Γ(U, ⊤) s
  have hs : (p₁ ⁻¹ᵁ U).toScheme.basicOpen s = g ⁻¹ᵁ U := by
    simp [s, U, Scheme.Hom.appLE, Scheme.preimage_basicOpen]
    rfl
  have hV : relationStableInterior p₁ p₂ U = U.ι ''ᵁ U.toScheme.basicOpen N := by
    ext x
    change x ∈ relationStableInterior p₁ p₂ U ↔ x ∈ U.ι ''ᵁ U.toScheme.basicOpen N
    rw [mem_relationStableInterior_iff]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨⟨x, hx⟩, (f.mem_basicOpen_projectiveNorm_iff hA hProj s (by simp)).mpr ?_, rfl⟩
      intro y hy
      rw [hs]
      change p₂ y.val ∈ U
      exact h y.val ((morphismRestrict_base_coe p₁ U y).symm.trans (congrArg Subtype.val hy))
    · rintro ⟨x, hx, rfl⟩
      change x.val ∈ U ∧ _
      refine ⟨x.property, ?_⟩
      intro y hy
      have hyU : y ∈ p₁ ⁻¹ᵁ U := p₁.mem_preimage.2 (hy ▸ x.property)
      let y' : p₁ ⁻¹ᵁ U := ⟨y, hyU⟩
      have hy' : f y' = x := Subtype.ext ((morphismRestrict_base_coe p₁ U y').trans hy)
      have h := (f.mem_basicOpen_projectiveNorm_iff hA hProj s (by simp)).mp hx y' hy'
      rw [hs] at h
      exact h
  rw [hV, U.ι.isAffineOpen_iff_of_isOpenImmersion]
  exact (isAffineOpen_top U).basicOpen N

#print axioms isAffineOpen_relationStableInterior_basicOpen

end
end GonalityDensity
