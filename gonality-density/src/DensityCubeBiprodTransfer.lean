import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! # Two-face injectivity under comparison isomorphisms -/

open CategoryTheory Limits

namespace GonalityDensity

universe u v u' v'

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]

/-- Two commuting squares transport joint injectivity. The source comparison must be a
monomorphism, and the target comparison can be arbitrary. -/
theorem mono_biprodLift_of_commSquares
    {A B₁ B₂ A' B₁' B₂' : C} (f : A ⟶ B₁) (g : A ⟶ B₂) (f' : A' ⟶ B₁') (g' : A' ⟶ B₂')
    (u : A ⟶ A') (v : B₁ ⟶ B₁') (w : B₂ ⟶ B₂')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ w = u ≫ g')
    [Mono u] (hMono : Mono (biprod.lift f' g')) : Mono (biprod.lift f g) := by
  have h : biprod.lift f g ≫ biprod.map v w = u ≫ biprod.lift f' g' := by
    ext
    · simpa using hf
    · simpa using hg
  have : Mono (biprod.lift f g ≫ biprod.map v w) := h ▸ inferInstanceAs (Mono (u ≫ biprod.lift f' g'))
  exact mono_of_mono _ (biprod.map v w)

/-- An additive functor takes joint injectivity to the monomorphism condition for the image
of the single morphism to the biproduct. -/
theorem mono_map_biprodLift_iff
    (F : C ⥤ D) [F.Additive] {A B₁ B₂ : C} (f : A ⟶ B₁) (g : A ⟶ B₂) :
    Mono (F.map (biprod.lift f g)) ↔ Mono (biprod.lift (F.map f) (F.map g)) := by
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  rw [← biprod.map_lift_mapBiprod F]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ mono_of_mono _ (F.mapBiprod B₁ B₂).hom⟩

end

#print axioms mono_biprodLift_of_commSquares
#print axioms mono_map_biprodLift_iff

end GonalityDensity
