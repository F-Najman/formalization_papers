import DensityCubeFibreCharts
import DensityCubeProductBaseChange

/-! # The actual rational-coordinate slice is a cartesian fibre witness -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type u} [Field k]
    {P Z : Scheme.{u}} (q : P ⟶ Spec (.of k)) (r : Z ⟶ Spec (.of k))
    (z : Spec (.of k) ⟶ Z) (hz : z ≫ r = 𝟙 _)

/-- The slice of the product over the chosen rational point of its second factor. -/
def cubeRationalSlice : P ⟶ pullback q r :=
  (IsPullback.of_hasPullback q r).lift (𝟙 P) (q ≫ z) (by rw [Category.id_comp, Category.assoc, hz,
    Category.comp_id])

/-- The displayed slice is the actual fibre over the rational point. -/
theorem isPullback_cubeRationalSlice :
    IsPullback (cubeRationalSlice q r z hz) q (pullback.snd q r) z := by
  have : IsIso (z ≫ r) := by rw [hz]; infer_instance
  have h : IsPullback (𝟙 P) q q (z ≫ r) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hz, Category.comp_id]⟩
  exact h.of_right' (IsPullback.of_hasPullback q r)

/-- A trivial coordinate slice gives a point of the scheme-theoretic trivial-fibre locus. -/
theorem mem_schemeTrivialFibreLocus_cubeRationalSlice
    (L : InvertibleSheaf (pullback q r))
    (h : LineBundleClass.pullback (cubeRationalSlice q r z hz) (LineBundleClass.mk L) = 1) :
    z (IsLocalRing.closedPoint k) ∈ schemeTrivialFibreLocus (pullback.snd q r) L :=
  mem_schemeTrivialFibreLocus_of_rational_slice r z hz (isPullback_cubeRationalSlice q r z hz) L h

#print axioms isPullback_cubeRationalSlice
#print axioms mem_schemeTrivialFibreLocus_cubeRationalSlice

end
end GonalityDensity
