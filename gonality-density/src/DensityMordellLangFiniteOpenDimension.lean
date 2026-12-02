import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# A finite open of the scheme-theoretic image preserves dimension
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
theorem topologicalKrullDim_image_eq_of_finite_open [IsIntegral X]
    [LocallyOfFiniteType (X ↘ S)] [LocallyOfFiniteType (Y ↘ S)]
    (f : X ⟶ Y) [f.IsOver S] [QuasiCompact f]
    (V : f.image.Opens) (hV : (V : Set f.image).Nonempty)
    [IsFinite (f.toImage ∣_ V)] [Surjective (f.toImage ∣_ V)] :
    topologicalKrullDim f.image = topologicalKrullDim X := by
  let q := f.imageι ≫ (Y ↘ S)
  have hq : LocallyOfFiniteType q := inferInstance
  have hTarget : Nonempty V := hV.to_subtype
  have hSource : Nonempty (f.toImage ⁻¹ᵁ V) :=
    (f.toImage ∣_ V).surjective.nonempty
  calc
    _ = topologicalKrullDim V :=
      (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType q V.ι.isOpenEmbedding).symm
    _ = topologicalKrullDim (f.toImage ⁻¹ᵁ V) :=
      ((f.toImage ∣_ V).topologicalKrullDim_eq_of_isClosedMap_of_surjective (f.toImage ∣_ V).isClosedMap).symm
    _ = _ := topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (X ↘ S)
      (f.toImage ⁻¹ᵁ V).ι.isOpenEmbedding

end GonalityDensity

#print axioms GonalityDensity.topologicalKrullDim_image_eq_of_finite_open
