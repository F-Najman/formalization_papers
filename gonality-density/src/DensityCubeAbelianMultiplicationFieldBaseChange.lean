import DensityCubeAbelianProjectivityNormOpen

/-! # Multiplication on the actual abelian base change -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The projection of the product on the new field is compatible with
multiplication on the actual base-changed abelian variety. -/
theorem abelianBaseChange_mul_projection
    {k K : Type u} [Field k] [Field K] [Algebra k K] (A : AbelianVariety k) :
    let f := A.toOver.hom
    let r := Spec.algebraMap k K
    let f' := (A.baseChange K).toOver.hom
    let π : (A.baseChange K).toScheme ⟶ A.toScheme := pullback.fst f r
    μ[(A.baseChange K).toOver].left ≫ π =
      pullback.lift (pullback.fst f' f' ≫ π) (pullback.snd f' f' ≫ π)
        (by
          simp only [Category.assoc]
          change pullback.fst f' f' ≫ pullback.fst f r ≫ f =
            pullback.snd f' f' ≫ pullback.fst f r ≫ f
          rw [pullback.condition]
          change pullback.fst f' f' ≫ f' ≫ r = pullback.snd f' f' ≫ f' ≫ r
          rw [pullback.condition_assoc]) ≫ μ[A.toOver].left := by
  intro f r f' π
  let G := A.toOver
  let F := Over.pullback r
  let m := Functor.LaxMonoidal.μ F G G
  have hc : μ[(A.baseChange K).toOver] = m ≫ F.map μ[G] := by
    have hh := A.baseChange_mul K
    change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ _ at hh
    simpa [m,F,G] using hh
  have hm : (F.map μ[G]).left ≫ π =
      pullback.fst (pullback.fst f f ≫ f) r ≫ μ[G].left := by
    exact pullback.lift_fst _ _ _
  rw [hc,Over.comp_left,Category.assoc,hm,← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · calc
      _ = pullback.fst f' f' ≫ π := Over.μ_pullback_left_fst_fst (f := r) G G
      _ = _ := by symm; apply pullback.lift_fst
  · calc
      _ = pullback.snd f' f' ≫ π := Over.μ_pullback_left_fst_snd (f := r) G G
      _ = _ := by symm; apply pullback.lift_snd

#print axioms abelianBaseChange_mul_projection

end GonalityDensity
