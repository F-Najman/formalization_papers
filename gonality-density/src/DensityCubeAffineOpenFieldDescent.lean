import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Affineness of an open descends along extension of fields -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false

/-- An open on a scheme over a field is affine if its actual pullback to a
field extension is affine. -/
theorem isAffineOpen_of_field_baseChange_preimage
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (U : X.Opens)
    (hU : IsAffineOpen ((pullback.fst f (Spec.algebraMap k K)) ⁻¹ᵁ U)) :
    IsAffineOpen U := by
  let r := Spec.algebraMap k K
  let q := pullback.fst f r
  let O := q ⁻¹ᵁ U
  have H := (isPullback_morphismRestrict q U).paste_vert (IsPullback.of_hasPullback f r)
  have h₀ : Surjective r := ⟨fun x => ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩⟩
  have h₁ : Flat r := by
    rw [show r = Spec.algebraMap k K from rfl, Spec.algebraMap,
      HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have h₂ : QuasiCompact r := inferInstanceAs (QuasiCompact (Spec.algebraMap k K))
  letI : IsAffine O.toScheme := hU
  have h₃ : IsAffineHom (O.ι ≫ pullback.snd f r) := inferInstance
  have hp : IsAffineHom (U.ι ≫ f) :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := @IsAffineHom) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) H.flip
        ⟨⟨h₀,h₁⟩,h₂⟩ h₃
  exact isAffine_of_isAffineHom (U.ι ≫ f)

#print axioms isAffineOpen_of_field_baseChange_preimage

end GonalityDensity
