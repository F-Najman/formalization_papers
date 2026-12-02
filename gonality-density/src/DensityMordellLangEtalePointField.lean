import DensityMordellLangGeometricPointField
import DensityMordellLangEtaleCoordinateRange
import TauCeti.AlgebraicGeometry.FiniteEtale.ConnectedComponent

/-! # Fields of geometric points of finite étale models -/

open CategoryTheory Limits AlgebraicGeometry
open IsDedekindDomain NumberField

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A geometric point over the generic point of a finite étale model at a finite place
generates an unramified residue extension inside its field of values. -/
theorem geometricPointField_isUnramifiedIn_of_finite_etale
    {k Ω : Type u} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (v : HeightOneSpectrum (𝓞 k)) {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (Localization.AtPrime v.asIdeal)))
    [IsFinite f] [Etale f]
    (t : Spec (CommRingCat.of Ω) ⟶ X)
    (ht : t ≫ f = Spec.algebraMap k Ω ≫ Spec.algebraMap (Localization.AtPrime v.asIdeal) k) :
    Algebra.IsUnramifiedIn (𝓞 (geometricPointField (k := k) t)) v.asIdeal := by
  let R := Localization.AtPrime v.asIdeal
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let x := t (IsLocalRing.closedPoint Ω)
  let U := X.connectedComponentOpen x
  let g := U.ι ≫ f
  have : IsFinite g := inferInstanceAs (IsFinite (U.ι ≫ f))
  have : Etale g := inferInstanceAs (Etale (U.ι ≫ f))
  have hRange : Set.range t ⊆ Set.range U.ι := by
    rintro y ⟨s, rfl⟩
    have hs : t s ∈ U := by
      rw [Subsingleton.elim s (IsLocalRing.closedPoint Ω)]
      exact mem_connectedComponent
    exact ⟨⟨t s, hs⟩, rfl⟩
  let t' := IsOpenImmersion.lift U.ι t hRange
  have ht' : t' ≫ U.ι = t := IsOpenImmersion.lift_fac _ _ _
  let Y := U.toScheme
  have : IsAffine Y := isAffine_of_isAffineHom g
  let B := Γ(Y, ⊤)
  let α := Spec.preimage (Y.isoSpec.inv ≫ g)
  let : Algebra R B := α.hom.toAlgebra
  have hα : Spec.algebraMap R B = Y.isoSpec.inv ≫ g := Spec.map_preimage _
  have hfin : IsFinite (Spec.algebraMap R B) := by rw [hα]; infer_instance
  have het : Etale (Spec.algebraMap R B) := by rw [hα]; infer_instance
  have : Module.Finite R B :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hfin)
  have : Algebra.Etale R B :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp het)
  have : ConnectedSpace (PrimeSpectrum B) :=
    Y.isoSpec.hom.homeomorph.connectedSpace_iff.mp (by
      change ConnectedSpace U.toScheme
      infer_instance)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (t' ≫ Y.isoSpec.hom)
  have hOver : φ.hom.comp (algebraMap R B) = (algebraMap k Ω).comp (algebraMap R k) := by
    have h : Spec.map φ ≫ Spec.algebraMap R B = Spec.algebraMap k Ω ≫ Spec.algebraMap R k := by
      rw [hφ, hα, Category.assoc, Iso.hom_inv_id_assoc]
      change t' ≫ U.ι ≫ f = _
      rw [← Category.assoc, ht', ht]
    rw [← Spec.map_comp, ← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hField : geometricPointField (k := k) t = IntermediateField.adjoin k (Set.range φ.hom) := by
    rw [← ht', geometricPointField_comp_of_surjectiveOnStalks, ←
      geometricPointField_comp_of_surjectiveOnStalks t' Y.isoSpec.hom, ← hφ]
    exact geometricPointField_specMap φ
  rw [hField]
  exact isUnramifiedIn_of_finite_etale_coordinateRange v B φ.hom hOver

#print axioms geometricPointField_isUnramifiedIn_of_finite_etale

end
end GonalityDensity
