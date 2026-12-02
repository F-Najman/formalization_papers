import DensityMordellLangSteinGroup
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty

/-!
# Normalization and descent along a smooth cover

The canonical map after smooth base change is itself the pullback of the
original first map. This allows finite étaleness and geometric connectedness
of the two maps to be checked after a smooth surjective base change.
-/

open CategoryTheory Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

/-- The normalization first map and its smooth base change form a
cartesian square. The square itself only uses the canonical comparison,
without assuming the comparison is invertible. -/
theorem isPullback_toNormalization_comparison {X S Y : Scheme.{u}}
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ S) :
    IsPullback ((pullback.snd f g).toNormalization ≫ f.normalizationPullback g)
      (pullback.fst f g) (pullback.fst f.fromNormalization g) f.toNormalization := by
  let t := (pullback.snd f g).toNormalization ≫ f.normalizationPullback g
  have h1 : t ≫ pullback.snd f.fromNormalization g = pullback.snd f g := by
    change ((pullback.snd f g).toNormalization ≫ f.normalizationPullback g) ≫ _ = _
    rw [Category.assoc, f.normalizationPullback_snd,
      (pullback.snd f g).toNormalization_fromNormalization]
  have h2 : t ≫ pullback.fst f.fromNormalization g = pullback.fst f g ≫ f.toNormalization := by
    change ((pullback.snd f g).toNormalization ≫ f.normalizationPullback g) ≫ _ = _
    rw [Category.assoc, f.toNormalization_normalizationPullback_fst]
  have h3 : IsPullback (t ≫ pullback.snd f.fromNormalization g) (pullback.fst f g)
      g (f.toNormalization ≫ f.fromNormalization) := by
    rw [h1, f.toNormalization_fromNormalization]
    exact (IsPullback.of_hasPullback f g).flip
  exact h3.of_right h2 (IsPullback.of_hasPullback f.fromNormalization g).flip

/-- The property package for a geometrically connected, finite étale
normalization factorization. -/
def HasFiniteEtaleNormalizationFactors {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] : Prop :=
  GeometricallyConnected f.toNormalization ∧ IsFinite f.fromNormalization ∧ Etale f.fromNormalization

set_option backward.isDefEq.respectTransparency false in
/-- The stated normalization properties are preserved by smooth base change. -/
theorem hasFiniteEtaleNormalizationFactors_pullback {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (g : Z ⟶ Y) [Smooth g]
    (h : HasFiniteEtaleNormalizationFactors f) :
    HasFiniteEtaleNormalizationFactors (pullback.snd f g) := by
  let t := f.normalizationPullback g
  have hTIso : IsIso t := inferInstanceAs (IsIso (f.normalizationPullback g))
  have hConn : GeometricallyConnected ((pullback.snd f g).toNormalization ≫ t) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected)
      (isPullback_toNormalization_comparison f g).flip h.1
  have hFin : IsFinite (pullback.snd f.fromNormalization g) :=
    MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback f.fromNormalization g) h.2.1
  have hEtale : Etale (pullback.snd f.fromNormalization g) :=
    MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback f.fromNormalization g) h.2.2
  refine ⟨(MorphismProperty.cancel_right_of_respectsIso @GeometricallyConnected _ t).mp hConn, ?_, ?_⟩
  · rw [← f.normalizationPullback_snd g]
    exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite t _).mpr hFin
  · rw [← f.normalizationPullback_snd g]
    exact (MorphismProperty.cancel_left_of_respectsIso @Etale t _).mpr hEtale

set_option backward.isDefEq.respectTransparency false in
/-- The stated normalization properties descend from a smooth surjective
quasi-compact base change. -/
theorem hasFiniteEtaleNormalizationFactors_of_smooth_cover {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (g : Z ⟶ Y) [Smooth g] [Surjective g] [QuasiCompact g]
    (h : HasFiniteEtaleNormalizationFactors (pullback.snd f g)) :
    HasFiniteEtaleNormalizationFactors f := by
  let t := f.normalizationPullback g
  have hTIso : IsIso t := inferInstanceAs (IsIso (f.normalizationPullback g))
  let _ : MorphismProperty.DescendsAlong @GeometricallyConnected.{u} @Surjective := by
    rw [GeometricallyConnected.eq_geometrically]
    exact geometrically_descendsAlong_surjective _ fun p _ _ _ _ ↦
      p.surjective.connectedSpace p.continuous
  have hComp : GeometricallyConnected ((pullback.snd f g).toNormalization ≫ t) :=
    (MorphismProperty.cancel_right_of_respectsIso @GeometricallyConnected _ t).mpr h.1
  have hPr : Surjective (pullback.fst f.fromNormalization g) := inferInstance
  have hConn : GeometricallyConnected f.toNormalization :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @GeometricallyConnected) (Q := @Surjective)
      (isPullback_toNormalization_comparison f g) hPr hComp
  have hG : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) g :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hFinComp : IsFinite (t ≫ pullback.snd f.fromNormalization g) :=
    (f.normalizationPullback_snd g).symm ▸ h.2.1
  have hEtComp : Etale (t ≫ pullback.snd f.fromNormalization g) :=
    (f.normalizationPullback_snd g).symm ▸ h.2.2
  exact ⟨hConn,
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsFinite) hG
      ((MorphismProperty.cancel_left_of_respectsIso @IsFinite t _).mp hFinComp),
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Etale) hG
      ((MorphismProperty.cancel_left_of_respectsIso @Etale t _).mp hEtComp)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The normalization properties are invariant under an isomorphism of
the source over a common base. -/
theorem hasFiniteEtaleNormalizationFactors_of_iso_source {X X' Y : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    (e : X ≅ X') (he : e.hom ≫ f' = f) (h : HasFiniteEtaleNormalizationFactors f') :
    HasFiniteEtaleNormalizationFactors f := by
  have he' : e.inv ≫ f = f' := by rw [← he, Iso.inv_hom_id_assoc]
  let E : f.normalization ≅ f'.normalization :=
    { hom := f.normalizationMap f' e.hom he
      inv := f'.normalizationMap f e.inv he'
      hom_inv_id := by
        apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
        · simp
        · simp
        · simp
      inv_hom_id := by
        apply Scheme.Hom.normalization.hom_ext f' _ _ f'.fromNormalization
        · simp
        · simp
        · simp }
  have hEI : IsIso E.hom := E.isIso_hom
  have hConn' : GeometricallyConnected (f.toNormalization ≫ E.hom) := by
    change GeometricallyConnected (f.toNormalization ≫ f.normalizationMap f' e.hom he)
    rw [Scheme.Hom.toNormalization_normalizationMap]
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected e.hom _).mpr h.1
  have hx : E.hom ≫ f'.fromNormalization = f.fromNormalization :=
    Scheme.Hom.normalizationMap_fromNormalization f f' e.hom he
  refine ⟨(MorphismProperty.cancel_right_of_respectsIso @GeometricallyConnected _ E.hom).mp hConn', ?_, ?_⟩
  · rw [← hx]
    exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite E.hom _).mpr h.2.1
  · rw [← hx]
    exact (MorphismProperty.cancel_left_of_respectsIso @Etale E.hom _).mpr h.2.2

end
end GonalityDensity

#print axioms GonalityDensity.isPullback_toNormalization_comparison
#print axioms GonalityDensity.hasFiniteEtaleNormalizationFactors_pullback
#print axioms GonalityDensity.hasFiniteEtaleNormalizationFactors_of_smooth_cover
#print axioms GonalityDensity.hasFiniteEtaleNormalizationFactors_of_iso_source
