import DensityCubePicardLocalizationSpread
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Spreading a Picard trivialization between actual affine pullbacks -/

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (S : Submonoid R) [IsLocalization S C]

/-- For a map of affine schemes, a line trivial after a localization of the base is trivial
on the pullback of one principal open of that base. -/
theorem exists_pullback_affinePrincipal_eq_one_of_affineLocalization
    (a : LineBundleClass (Spec (.of B)))
    (ha : LineBundleClass.pullback (pullback.fst (Spec.algebraMap R B) (Spec.algebraMap R C)) a = 1) :
    ∃ r ∈ S, LineBundleClass.pullback
      (pullback.fst (Spec.algebraMap R B) (Spec.algebraMap R (Localization.Away r))) a = 1 := by
  let E := B ⊗[R] C
  have hE : IsLocalization (S.map (algebraMap R B)) E := IsLocalization.tensor C S
  have hLoc : LineBundleClass.pullback (Spec.algebraMap B E) a = 1 := by
    change LineBundleClass.pullback (Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[R] C)))) a = 1
    rw [← pullbackSpecIso_inv_fst' R B C, ← LineBundleClass.pullback_comp, ha,
      LineBundleClass.pullback_one]
  obtain ⟨r, hr, ht⟩ := exists_pullback_spec_away_eq_one_of_localization S a hLoc
  let D := Localization.Away r
  let E' := B ⊗[R] D
  have hE' : IsLocalization.Away (algebraMap R B r) E' := by
    have h := IsLocalization.tensor D (Submonoid.powers r) (S := B)
    simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using h
  let e := IsLocalization.algEquiv (Submonoid.powers (algebraMap R B r))
    (Localization.Away (algebraMap R B r)) E'
  let i := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hi : i ≫ Spec.algebraMap B (Localization.Away (algebraMap R B r)) = Spec.algebraMap B E' := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact e.commutes x
  refine ⟨r, hr, (LineBundleClass.pullbackEquiv (pullbackSpecIso R B D).symm).injective ?_⟩
  change LineBundleClass.pullback (pullbackSpecIso R B D).inv
      (LineBundleClass.pullback (pullback.fst (Spec.algebraMap R B) (Spec.algebraMap R D)) a) =
    LineBundleClass.pullback (pullbackSpecIso R B D).inv 1
  rw [LineBundleClass.pullback_comp, pullbackSpecIso_inv_fst', LineBundleClass.pullback_one]
  change LineBundleClass.pullback (Spec.algebraMap B E') a = 1
  rw [← hi, ← LineBundleClass.pullback_comp, ht, LineBundleClass.pullback_one]

#print axioms exists_pullback_affinePrincipal_eq_one_of_affineLocalization

end
end GonalityDensity
