import DensityCubeAbelianProjectivityNormOpen

/-! # Surjectivity of chart translation over the original field -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- Translation along a nonempty parameter chart is surjective over the
ground field. The first coordinate may vary over arbitrary residue fields. -/
theorem surjective_abelianParameterMultiplication_over_field
    {k : Type u} [Field k] (A : AbelianVariety k) (P : AbelianFiniteFlatParameter A) :
    Surjective (abelianParameterMultiplication A P) := by
  let S := Spec (.of k)
  let w := P.parameterMap ≫ Spec.algebraMap k (Localization.Away P.denominator)
  let f := A.toOver.hom
  let X := pullback w f
  let p := pullback.fst w f
  let q := pullback.snd w f
  let E : Over S := Over.mk (p ≫ w)
  let c : E ⟶ A.toOver := Over.homMk (p ≫ P.immersion)
    (by rw [Category.assoc,P.commutes]; rfl)
  let a : E ⟶ A.toOver := Over.homMk q pullback.condition.symm
  let r : E ⟶ A.toOver := c⁻¹ * a
  let t : X ⟶ X := pullback.lift p r.left r.w.symm
  have ht₀ : t ≫ p = p := pullback.lift_fst _ _ _
  have ht₁ : t ≫ q = r.left := pullback.lift_snd _ _ _
  have hm : t ≫ abelianParameterMultiplication A P = q := by
    have hg : t ≫ cubeProductMap P.immersion (𝟙 A.toScheme) P.commutes
        (Category.id_comp f) = (CartesianMonoidalCategory.lift c r).left := by
      apply pullback.hom_ext
      · rw [Category.assoc,cubeProductMap_fst]
        change t ≫ p ≫ P.immersion = _
        rw [← Category.assoc,ht₀]
        exact (pullback.lift_fst c.left r.left (c.w.trans r.w.symm)).symm
      · rw [Category.assoc,cubeProductMap_snd,Category.comp_id]
        change t ≫ q = _
        rw [ht₁]
        exact (pullback.lift_snd c.left r.left (c.w.trans r.w.symm)).symm
    rw [abelianParameterMultiplication, ← Category.assoc, hg]
    change (c * r).left = a.left
    rw [show c * r = a by simp [r]]
  have hw : Surjective w := by
    refine ⟨fun x => ?_⟩
    obtain ⟨z⟩ := P.nonempty
    exact ⟨z,Subsingleton.elim _ _⟩
  have hq : Surjective q := MorphismProperty.pullback_snd w f hw
  refine ⟨fun x => ?_⟩
  obtain ⟨y,hy⟩ := hq.surj x
  exact ⟨t y,(congrArg (fun m : X ⟶ A.toScheme => m y) hm).trans hy⟩

#print axioms surjective_abelianParameterMultiplication_over_field

end GonalityDensity
