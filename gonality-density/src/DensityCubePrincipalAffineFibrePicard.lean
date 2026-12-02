import DensityCubePrincipalAffinePicard
import Mathlib.AlgebraicGeometry.Fiber

/-! # Picard triviality on the actual fibres of an affine parameter product -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type u} [Field k] {d : ℕ} (a : MvPolynomial (Fin d) k)

/-- Transport Picard triviality to a pullback with an arbitrary map from the spectrum
of a factorial domain, using the algebra structure encoded by that map. -/
theorem subsingleton_lineBundleClass_principalAffine_pullback_of_spec (ha : a ≠ 0)
    {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (g : Spec (.of R) ⟶ Spec (.of k)) :
    Subsingleton (LineBundleClass (pullback g (Spec.algebraMap k (Localization.Away a)))) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  let _ : Algebra k R := φ.hom.toAlgebra
  exact subsingleton_lineBundleClass_principalAffine_baseChange (R := R) a ha

/-- Every actual scheme-theoretic fibre of the projection from a principal affine parameter
product has trivial Picard group, including the generic fibre. -/
theorem subsingleton_lineBundleClass_principalAffine_product_fibre (ha : a ≠ 0)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    Subsingleton (LineBundleClass ((pullback.snd (Spec.algebraMap k (Localization.Away a)) f).fiber x)) := by
  let b := Spec.algebraMap k (Localization.Away a)
  let q := pullback.snd b f
  let t := X.fromSpecResidueField x
  let e : q.fiber x ≅ pullback (t ≫ f) b :=
    ((IsPullback.of_hasPullback q t).paste_horiz (IsPullback.of_hasPullback b f)).isoPullback ≪≫
      pullbackSymmetry b (t ≫ f)
  have hPic : Subsingleton (LineBundleClass (pullback (t ≫ f) b)) :=
    subsingleton_lineBundleClass_principalAffine_pullback_of_spec a ha (t ≫ f)
  exact (LineBundleClass.pullbackEquiv e).symm.toEquiv.subsingleton

#print axioms subsingleton_lineBundleClass_principalAffine_pullback_of_spec
#print axioms subsingleton_lineBundleClass_principalAffine_product_fibre

end
end GonalityDensity
