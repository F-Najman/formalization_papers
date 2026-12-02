import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Exact base change of the set of parameters whose fibre avoids a closed set -/

open AlgebraicGeometry CategoryTheory Limits

namespace GonalityDensity

universe u

/-- Set-theoretic image commutes with schematic base change on underlying
points. In particular, a norm open defined by taking the complement of a
finite image commutes with base change. -/
theorem set_preimage_image_of_isPullback
    {X' Y' X Y : Scheme.{u}} {p : X' ⟶ Y'} {f : X' ⟶ X}
    {g : Y' ⟶ Y} {q : X ⟶ Y}
    (h : IsPullback p f g q) (S : Set X) :
    g ⁻¹' (q '' S) = p '' (f ⁻¹' S) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := hy
    obtain ⟨z,hzy,hzx⟩ := Scheme.exists_preimage_of_isPullback h y x hxy.symm
    refine ⟨z,?_,hzy⟩
    change f z ∈ S
    change f z = x at hzx
    rwa [hzx]
  · rintro ⟨z,hz,rfl⟩
    exact ⟨f z,hz,congrArg (fun r : X' ⟶ Y => r z) h.w.symm⟩

#print axioms set_preimage_image_of_isPullback

end GonalityDensity
