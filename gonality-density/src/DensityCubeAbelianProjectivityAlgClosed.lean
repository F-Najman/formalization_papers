import DensityCubeAbelianProjectivitySliceClass
import DensityCubePrincipalAffinePicardSpread
import DensityCubePrincipalAffineGeometricIntegrality
import DensityCubeVerticalPicardDescent

/-! # Projectivity of abelian varieties over algebraically closed fields -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- Picard classes on the actual principal affine parameter product of the
abelian variety descend along its second projection. -/
theorem exists_pullback_lineBundleClass_abelianFiniteFlatParameter
    {k : Type u} [Field k] (A : AbelianVariety k) (P : AbelianFiniteFlatParameter A)
    (a : LineBundleClass (pullback (Spec.algebraMap k (Localization.Away P.denominator))
      A.toOver.hom)) :
    ∃ c : LineBundleClass A.toScheme,
      LineBundleClass.pullback (pullback.snd
        (Spec.algebraMap k (Localization.Away P.denominator)) A.toOver.hom) c = a := by
  let b := Spec.algebraMap k (Localization.Away P.denominator)
  let f := A.toOver.hom
  let T := pullback b f
  let q := pullback.snd b f
  have hbs : Smooth b := by
    rw [show b = Spec.algebraMap k (Localization.Away P.denominator) from rfl, Spec.algebraMap,
      HasRingHomProperty.Spec_iff (P := @Smooth)]
    have : Algebra.Smooth (MvPolynomial (Fin P.dimension) k) (Localization.Away P.denominator) :=
      Algebra.Smooth.of_isLocalization_Away P.denominator
    exact RingHom.smooth_algebraMap.mpr
      (Algebra.Smooth.comp k (MvPolynomial (Fin P.dimension) k) (Localization.Away P.denominator))
  have hs : Smooth q := inferInstanceAs (Smooth (pullback.snd b f))
  have hf : Flat q := inferInstance
  have ho : UniversallyOpen q := inferInstance
  have hb : GeometricallyIntegral b :=
    geometricallyIntegral_principalAffineStructure P.denominator P.denominator_ne_zero
  have hq : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.snd b f))
  have hi : IsIntegral T := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q
  have hn : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian q
  have hc : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace q
  have hd : IsNoetherian T := ⟨⟩
  letI (x : T) : UniqueFactorizationMonoid (T.presheaf.stalk x) := by
    have h : Smooth (q ≫ f) := inferInstance
    have := isRegularLocalRing_stalk_of_smooth (q ≫ f) x
    exact uniqueFactorizationMonoid_of_regularLocalRing _
  letI (x : A.toScheme) : UniqueFactorizationMonoid (A.toScheme.presheaf.stalk x) := by
    have := isRegularLocalRing_stalk_of_smooth f x
    exact uniqueFactorizationMonoid_of_regularLocalRing _
  obtain ⟨U,hU,htriv⟩ := exists_trivial_lineBundleClass_on_principalAffine_product_preimage
    P.denominator P.denominator_ne_zero f a
  exact exists_pullback_lineBundleClass_of_trivial_on_preimage q hU htriv

/-- The projectivity theorem for an abelian variety over an algebraically
closed field, for its given structure morphism. -/
theorem isProjectiveOver_abelianVariety_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] (A : AbelianVariety k) :
    @Scheme.IsProjectiveOver k _ A.toScheme ⟨A.toOver.hom⟩ := by
  obtain ⟨P⟩ := nonempty_abelianFiniteFlatParameter A
  obtain ⟨U,hU,hmem,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint A.toScheme ∈ (⊤ : A.toScheme.Opens) from trivial)
  exact isProjectiveOver_abelianVariety_of_normClass_descends A P hU ⟨_,hmem⟩
    (fun L _ _ => exists_pullback_lineBundleClass_abelianFiniteFlatParameter A P (.mk L))

#print axioms exists_pullback_lineBundleClass_abelianFiniteFlatParameter
#print axioms isProjectiveOver_abelianVariety_of_isAlgClosed

end GonalityDensity
