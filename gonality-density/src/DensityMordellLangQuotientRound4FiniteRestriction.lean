import DensityMordellLangQuotientRound4GenericFinite
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Finite principal restriction of an affine étale morphism
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace GonalityDensity

noncomputable section

universe u

/-- Finiteness of the induced map between principal localizations is
independent of the chosen models of the two localization rings. -/
theorem finite_awayMap_of_finite_standardAwayMap
    {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (g : A →+* B) (r : A) [Algebra A A'] [Algebra B B']
    [IsLocalization.Away r A'] [IsLocalization.Away (g r) B']
    (hf : (Localization.awayMap g r).Finite) :
    (IsLocalization.Away.map A' B' g r).Finite := by
  let eA := IsLocalization.algEquiv (.powers r) (Localization.Away r) A'
  let eB := IsLocalization.algEquiv (.powers (g r)) (Localization.Away (g r)) B'
  let f := IsLocalization.Away.map A' B' g r
  have hEq : f.comp eA.toRingEquiv.toRingHom =
      eB.toRingEquiv.toRingHom.comp (Localization.awayMap g r) := by
    apply IsLocalization.ringHom_ext (.powers r)
    ext x
    change f (eA (algebraMap A (Localization.Away r) x)) =
      eB (Localization.awayMap g r (algebraMap A (Localization.Away r) x))
    rw [eA.commutes, show f (algebraMap A A' x) = algebraMap B B' (g x) from
      IsLocalization.map_eq _ _, show Localization.awayMap g r
        (algebraMap A (Localization.Away r) x) = algebraMap B (Localization.Away (g r)) (g x)
        from IsLocalization.map_eq _ _, eB.commutes]
  have hA := RingHom.Finite.of_surjective eA.symm.toRingEquiv.toRingHom eA.symm.surjective
  have hB := RingHom.Finite.of_surjective eB.toRingEquiv.toRingHom eB.surjective
  have h := ((hB.comp hf).comp hA : (eB.toRingEquiv.toRingHom.comp
    (Localization.awayMap g r)).comp eA.symm.toRingEquiv.toRingHom |>.Finite)
  rw [← hEq] at h
  convert h using 1
  ext x
  exact congrArg f (eA.apply_symm_apply x).symm

set_option backward.isDefEq.respectTransparency false in
/-- An étale map between affine schemes is finite on a principal neighbourhood
of the generic point of its integral characteristic-zero target. -/
theorem exists_finite_morphismRestrict_basicOpen_of_etale_of_affine
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsIntegral Y] [CharZero Γ(Y, ⊤)]
    (f : X ⟶ Y) [Etale f] :
    ∃ r : Γ(Y, ⊤), genericPoint Y ∈ Y.basicOpen r ∧ IsFinite (f ∣_ Y.basicOpen r) := by
  have he := HasRingHomProperty.appTop (P := @Etale) f (show Etale f by infer_instance)
  let := f.appTop.hom.toAlgebra
  have : Algebra.Etale Γ(Y, ⊤) Γ(X, ⊤) := he.toAlgebra
  obtain ⟨r, hr, hf⟩ := exists_finite_away_of_etale Γ(Y, ⊤) Γ(X, ⊤)
  have h0 : genericPoint Y ∈ (⊤ : Y.Opens) := by simp
  have hm : genericPoint Y ∈ Y.basicOpen r := by
    apply (Scheme.mem_basicOpen Y r (genericPoint Y) h0).mpr
    refine isUnit_iff_ne_zero.mpr (fun hn ↦ hr ?_)
    exact (germ_injective_of_isIntegral Y (genericPoint Y) h0)
      (hn.trans (map_zero (Y.presheaf.germ ⊤ (genericPoint Y) h0).hom).symm)
  refine ⟨r, hm, ?_⟩
  have : IsAffine (Y.basicOpen r) := (isAffineOpen_top Y).basicOpen r
  rw [HasAffineProperty.iff_of_isAffine (P := @IsFinite)]
  constructor
  · change IsAffine (f ⁻¹ᵁ Y.basicOpen r)
    rw [Scheme.preimage_basicOpen_top]
    exact (isAffineOpen_top X).basicOpen _
  · rw [morphismRestrict_appTop, CommRingCat.hom_comp,
      RingHom.finite_respectsIso.cancel_right_isIso]
    change (Scheme.Hom.app f ((Y.basicOpen r).ι ''ᵁ ⊤)).hom.Finite
    rw [Scheme.Opens.ι_image_top, (isAffineOpen_top Y).app_basicOpen_eq_away_map f
      (isAffineOpen_top X), CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso]
    exact finite_awayMap_of_finite_standardAwayMap f.appTop.hom r hf

#print axioms finite_awayMap_of_finite_standardAwayMap
#print axioms exists_finite_morphismRestrict_basicOpen_of_etale_of_affine

end
end GonalityDensity
