import DensityMordellLangAbelianPolarizationSymmetric
import DensityMordellLangSegreTwistingSheaf

/-! # Mordell–Weil for the rational points of a projective abelian variety -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree-one class of the polynomial Segre morphism is the product of the pulled-back
degree-one classes, by the isomorphism of the underlying twisting sheaves. -/
theorem segreTwistClassRelation (k σ : Type u) [Field k] :
    SegreTwistClassRelation k σ := by
  let L := polynomialProjectiveTwist k σ 1
  let L₂ := polynomialProjectiveTwist k (σ × σ) 1
  let a := Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k)
  let p := pullback.fst a a
  let q := pullback.snd a a
  let s := Proj.segre (σ := σ) (τ := σ) k
  change LineBundleClass.pullback s (LineBundleClass.mk L₂) =
    LineBundleClass.pullback p (LineBundleClass.mk L) * LineBundleClass.pullback q (LineBundleClass.mk L)
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
    ← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff]
  let M := (InvertibleSheaf.pullback p).obj L
  let N := (InvertibleSheaf.pullback q).obj L
  obtain ⟨e⟩ := nonempty_segrePullbackTwistingSheafOneIso (k := k) (σ := σ) (τ := σ)
  exact ⟨e ≪≫ (InvertibleSheaf.tensorProductObjIso M N).symm⟩

variable {k : Type u} [Field k] [NumberField k] (A : AbelianVariety k)

local instance abelianMordellWeilOver : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩

/-- Mordell–Weil finite generation for the actual group of rational points of any projective
abelian variety over a number field. -/
theorem moduleFinite_rationalPointGroup_of_projectiveAbelianVariety
    [A.toScheme.IsProjectiveOver k] :
    Module.Finite ℤ (Additive ((𝟙_ (Over (Spec (.of k)))) ⟶ A.toOver)) :=
  moduleFinite_rationalPointGroup_of_projective_segreClass A (fun σ ↦ segreTwistClassRelation k σ)

#print axioms segreTwistClassRelation
#print axioms moduleFinite_rationalPointGroup_of_projectiveAbelianVariety

end
end GonalityDensity
