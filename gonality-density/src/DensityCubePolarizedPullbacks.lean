import DensityMordellLangWeightedLineBundle
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-! # Symmetric polarization identities on actual scheme morphisms -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] (J : AbelianVariety k) (L : LineBundleClass J.toScheme)
  (hSym : LineBundleClass.pullback (ι[J.toOver]).left L = L)
  (hCube : CubicalLineBundleClass J L)

include hSym hCube in
/-- For a symmetric cubical line bundle the actual multiplication-by-`m` pullback is
its `m²`-th tensor power. -/
theorem pullback_npow_lineBundleClass_of_symmetric_cubical (m : ℕ) :
    let mulMap : J.toOver ⟶ J.toOver := (𝟙 J.toOver) ^ m
    LineBundleClass.pullback mulMap.left L = L ^ (m ^ 2) := by
  let x : Additive (J.toOver ⟶ J.toOver) := Additive.ofMul (𝟙 J.toOver)
  have h := abelianPullbackClass_weighted_difference J L hSym hCube J.toOver m 0 x x
  simp only [zero_nsmul, sub_zero, add_zero, Nat.mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  let mulMap : J.toOver ⟶ J.toOver := (𝟙 J.toOver) ^ m
  change LineBundleClass.pullback mulMap.left L =
    (LineBundleClass.pullback (𝟙 J.toOver : J.toOver ⟶ J.toOver).left L) ^ (m ^ 2) at h
  simpa only [Over.id_left, LineBundleClass.pullback_id] using h

#print axioms pullback_npow_lineBundleClass_of_symmetric_cubical

end
end GonalityDensity
