import DensityMordellLangQuotientRound4FiniteStageRelation

/-!
# Faithfully flat descent of a quotient projection and kernel pair
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem mem_of_baseChange_iso {S S' : Scheme.{u}} (s : S' ⟶ S)
    [Surjective s] [Flat s] [QuasiCompact s] {X Y : Over S} {X' Y' : Over S'}
    (q : X ⟶ Y) (q' : X' ⟶ Y')
    (a : (Over.pullback s).obj X ≅ X') (b : (Over.pullback s).obj Y ≅ Y')
    (h : (Over.pullback s).map q ≫ b.hom = a.hom ≫ q')
    (M : MorphismProperty Scheme.{u}) [M.RespectsIso]
    [M.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (hq : M q'.left) : M q.left := by
  have : IsIso a.hom.left := (Over.forget S').map_isIso a.hom
  have : IsIso b.hom.left := (Over.forget S').map_isIso b.hom
  have h₀ : M ((Over.pullback s).map q).left := by
    apply (M.cancel_right_of_respectsIso _ b.hom.left).mp
    have h' := congrArg (fun f ↦ Over.Hom.left f) h
    rw [Over.comp_left, Over.comp_left] at h'
    rw [h']
    exact (M.cancel_left_of_respectsIso a.hom.left _).mpr hq
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (Over.isPullback_pullback_map_left s q)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h₀

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Suppose a ground-field relation is carried to the kernel pair of a
faithfully flat projection, and this projection has a model over an
intermediate base. The model is an fppf projection with the corresponding
kernel pair over the intermediate base. -/
theorem fppf_kernelPair_of_intermediateModel {S S₀ S' : Scheme.{u}}
    (g₀ : S₀ ⟶ S) (s : S' ⟶ S₀) [Surjective s] [Flat s] [QuasiCompact s]
    (g : S' ⟶ S) (hg : s ≫ g₀ = g)
    {R X : Over S} (p₁ p₂ : R ⟶ X) {Q : Over S₀} {P : Over S'}
    (q₀ : (Over.pullback g₀).obj X ⟶ Q) (q : (Over.pullback g).obj X ⟶ P)
    (e : (Over.pullback s).obj Q ≅ P)
    (he : (Over.pullback s).map q₀ ≫ e.hom = (Over.pullbackCompIsoOfEq hg).hom.app X ≫ q)
    [Flat q.left] [Surjective q.left] [LocallyOfFinitePresentation q.left]
    (hK : IsKernelPair q ((Over.pullback g).map p₁) ((Over.pullback g).map p₂)) :
    Flat q₀.left ∧ Surjective q₀.left ∧ LocallyOfFinitePresentation q₀.left ∧
      IsKernelPair q₀ ((Over.pullback g₀).map p₁) ((Over.pullback g₀).map p₂) := by
  let F₀ := Over.pullback g₀
  let F₁ := Over.pullback s
  let E := Over.pullbackCompIsoOfEq hg
  have hFlat₀ : Flat q₀.left := mem_of_baseChange_iso s q₀ q (E.app X) e he @Flat inferInstance
  have hSurj₀ : Surjective q₀.left :=
    mem_of_baseChange_iso s q₀ q (E.app X) e he @Surjective inferInstance
  have hLFP₀ : LocallyOfFinitePresentation q₀.left :=
    mem_of_baseChange_iso s q₀ q (E.app X) e he @LocallyOfFinitePresentation inferInstance
  have hK₁ : IsKernelPair (F₁.map q₀) (F₁.map (F₀.map p₁)) (F₁.map (F₀.map p₂)) :=
    hK.of_iso' (E.app R) (E.app X) (E.app X) e
      (E.hom.naturality p₁).symm (E.hom.naturality p₂).symm he.symm he.symm
  exact ⟨hFlat₀, hSurj₀, hLFP₀, isPullback_of_fpqc_pullback s hK₁⟩

#print axioms fppf_kernelPair_of_intermediateModel

end
end GonalityDensity
