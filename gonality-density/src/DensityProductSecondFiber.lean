import DensityProductFiberDegree
import DensityProductClopenIntersection

/-!
# Cartier intersections on fibres of the second projection
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

variable {k : Type u} [Field k] {C B : Scheme.{u}}
  [C.Over (Spec (.of k))] [B.Over (Spec (.of k))]
  [C.IsProjectiveOver k] [B.IsProjectiveOver k]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (B ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]
  [GeometricallyConnected (B ↘ Spec (.of k))]

local notation "c" => (C ↘ Spec (CommRingCat.of k))
local notation "b" => (B ↘ Spec (CommRingCat.of k))
local notation "Y" => (pullback c b : Scheme)

local instance secondFibreProductOver : (Y).Over (Spec (.of k)) := ⟨pullback.fst c b ≫ c⟩

/-- Intersection with a class from the second factor equals its degree times
the degree of the first class on the actual second-projection fibre. -/
theorem classIntersectionNumber_pullback_second_curve_eq_mul_fiber_degree
    (y : Spec (.of k) ⟶ B) (hy : y ≫ b = 𝟙 _)
    (H : LineBundleClass B) (L : LineBundleClass (Y)) :
    Chow.classIntersectionNumber k Y L (LineBundleClass.pullback (pullback.snd c b) H) =
      LineBundleClass.eulerDegree k H *
        LineBundleClass.eulerDegree k
          (LineBundleClass.pullback (productFiber b c y hy ≫ (pullbackSymmetry b c).hom) L) := by
  let e := (pullbackSymmetry b c).hom
  let : (pullback b c : Scheme).Over (Spec (.of k)) := ⟨pullback.fst b c ≫ b⟩
  have he : e.IsOver (Spec (.of k)) := ⟨by
    change e ≫ pullback.fst c b ≫ c = pullback.fst b c ≫ b
    rw [← Category.assoc, show e ≫ pullback.fst c b = pullback.snd b c by simp [e],
      pullback.condition]⟩
  rw [← classIntersectionNumber_pullback_of_iso e, LineBundleClass.pullback_comp,
    show e ≫ pullback.snd c b = pullback.fst b c by simp [e],
    classIntersectionNumber_pullback_curve_eq_mul_fiber_degree y hy, LineBundleClass.pullback_comp]

#print axioms classIntersectionNumber_pullback_second_curve_eq_mul_fiber_degree

end
end GonalityDensity
