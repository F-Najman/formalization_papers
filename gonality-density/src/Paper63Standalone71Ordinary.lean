import IgusaOrdinaryPointDVR
import IgusaProperTameDescent
import IgusaFullLevelUniversalNormalizationFibre
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Étaleness of the proper Igusa map over an ordinary full-level point -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open IsLocalRing ModuliProblem
open IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass IgusaOrdinaryScheme
open IgusaAuxiliaryOrdinary IgusaAuxiliaryModuli IgusaPrimitiveDivisor IgusaProperTameDescent

namespace Paper63
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

universe u

private theorem isSeparable_stalkResidue_of_rational_section {K : Type u} [Field K]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Spec (.of K))
    (s : Spec (.of K) ⟶ X) (hs : s ≫ f ≫ p = 𝟙 _) (z : Spec (.of K)) :
    letI := (f.stalkMap (s z)).hom.toAlgebra
    letI : IsLocalHom (algebraMap (Y.presheaf.stalk (f (s z))) (X.presheaf.stalk (s z))) :=
      inferInstanceAs (IsLocalHom (f.stalkMap (s z)).hom)
    Algebra.IsSeparable (ResidueField (Y.presheaf.stalk (f (s z))))
      (ResidueField (X.presheaf.stalk (s z))) := by
  let := (f.stalkMap (s z)).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f (s z))) (X.presheaf.stalk (s z))) :=
    inferInstanceAs (IsLocalHom (f.stalkMap (s z)).hom)
  have hcomp := TauCeti.AlgebraicGeometry.isIso_residueFieldMap_of_section hs z
  rw [Scheme.residueFieldMap_comp] at hcomp
  have hpre := TauCeti.AlgebraicGeometry.isIso_residueFieldMap_of_section
    (show (s ≫ f) ≫ p = 𝟙 _ by rw [Category.assoc, hs]) z
  have : IsIso (p.residueFieldMap (f (s z))) := hpre
  have : IsIso (f.residueFieldMap (s z)) := IsIso.of_isIso_comp_left (p.residueFieldMap (f (s z))) _
  have hSurj := (ConcreteCategory.bijective_of_isIso (f.residueFieldMap (s z))).2
  change Function.Surjective (algebraMap (ResidueField (Y.presheaf.stalk (f (s z))))
    (ResidueField (X.presheaf.stalk (s z)))) at hSurj
  constructor
  intro b
  obtain ⟨a, rfl⟩ := hSurj b
  exact isSeparable_algebraMap a

private theorem normalization_etale_at_of_etale_at
    {K : Type u} [Field K] [PerfectField K] {X S Y : Scheme.{u}} [IsIntegral X]
    [QuasiSeparatedSpace Y] (m : S ⟶ Spec (.of K)) [Smooth m]
    (f : X ⟶ S) [IsFinite f] (j : S ⟶ Y) [IsOpenImmersion j]
    [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (y : S) (h : ∀ x : X, f x = y → ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f))
    (w : coverNormalization f j) (hw : coverNormalizationMap f j w = j y)
    (hfin : IsFinite (coverNormalizationMap f j)) :
    ∃ U : (coverNormalization f j).Opens, w ∈ U ∧ Etale (U.ι ≫ coverNormalizationMap f j) := by
  let N := (X.fromSpecStalk (genericPoint X)).normalization
  let v : N ⟶ X := (X.fromSpecStalk (genericPoint X)).fromNormalization
  let i : N ⟶ coverNormalization f j := coverNormalizationInterior f j
  let q := coverNormalizationMap f j
  let H := coverNormalizationInterior_isPullback f j
  obtain ⟨z, hzw, hzy⟩ := Scheme.exists_preimage_of_isPullback H w y hw
  change i z = w at hzw
  change f (v z) = y at hzy
  obtain ⟨U, hzU, hU⟩ := h (v z) hzy
  have : Smooth (U.ι ≫ (f ≫ m)) := by
    rw [← Category.assoc]
    exact inferInstanceAs (Smooth ((U.ι ≫ f) ≫ m))
  let x : U.toScheme := ⟨v z, hzU⟩
  have hreg : IsRegularLocalRing (U.toScheme.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (U.ι ≫ (f ≫ m)) x
  have hIsoU : IsIso (U.ι.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp
    (inferInstanceAs (IsOpenImmersion U.ι))).2 x
  have : IsRegularLocalRing (X.presheaf.stalk (v z)) := by
    let e := (@asIso _ _ _ _ (U.ι.stalkMap x) hIsoU).commRingCatIsoToRingEquiv
    exact IsRegularLocalRing.of_ringEquiv e.symm
  obtain ⟨V, -, hzV, hIsoV⟩ := normalization_isIso_near_regular (f ≫ m) (v z)
  let W := v ⁻¹ᵁ V
  let a : W.toScheme ⟶ X := (v ∣_ V) ≫ V.ι
  have ha : a = W.ι ≫ v := morphismRestrict_ι v V
  have : Etale a := inferInstanceAs (Etale ((v ∣_ V) ≫ V.ι))
  let z' : W.toScheme := ⟨z, hzV⟩
  have hz' : a z' = v z := congrArg (fun (t : W.toScheme ⟶ X) ↦ t z') ha
  have h0 : ∃ U : X.Opens, a z' ∈ U ∧ Etale (U.ι ≫ f) := ⟨U, hz' ▸ hzU, hU⟩
  obtain ⟨R, hzR, hR⟩ := (Scheme.Hom.exists_etale_iff_of_etale_square f (a ≫ f)
    a (𝟙 _) (by simp) z').mp h0
  let b := R.ι ≫ W.ι
  have hcomp : b ≫ (v ≫ f) = R.ι ≫ (a ≫ f) := by
    rw [ha]
    simp only [b, Category.assoc]
  have : Etale (b ≫ (v ≫ f)) := hcomp.symm ▸ hR
  have : IsFinite v := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (f ≫ m)
  have h1 : ∃ U : N.Opens, z ∈ U ∧ Etale (U.ι ≫ (v ≫ f)) :=
    Scheme.Hom.exists_etale_of_etale_comp b (v ≫ f) ⟨z', hzR⟩ (Flat.stalkMap _ _)
  have h2 := (Scheme.Hom.exists_etale_iff_of_etale_square q (v ≫ f) i j H.w z).mpr h1
  rwa [hzw] at h2

section Marked

variable {K : Type} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p]
  [NeZero N] (T : Mark K p N) (n : ℕ)

private abbrev baseSpec (K : Type) [Field K] := Spec (.of K)
local notation "S" => baseSpec K
local notation "pK" => Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of K)
private abbrev markedObject {K : Type} [Field K] (E : EllipticCurveGeom (baseSpec K)) :=
  EllObj.mk (baseSpec K) (𝟙 _) E

private abbrev MarkAt (E : EllipticCurveGeom (Spec (.of K))) (M : ℕ) [NeZero M] :=
  (gamma (Spec (.of K)) M).obj (op (markedObject E))

/-- The actual affine absolute forgetful map is étale at every point above an
ordinary geometric full-level marking. -/
theorem lemma71_etale_at_ordinary_affine
    {E : EllipticCurveGeom (Spec (.of K))} (hOrd : IsGeometricallyOrdinary E p)
    (α : MarkAt E N)
    (hα : classifyFullLevel (X := markedObject E) α (closedPoint K) ∈ connectedComponent T.point)
    (x : T.positive n)
    (hx : T.projection n x = componentSection T α hα (closedPoint K)) :
    ∃ U : (T.positive n).Opens, x ∈ U ∧ Etale (U.ι ≫ T.projection n) := by
  let s := componentSection T α hα
  let b := componentClassifyFamily T α hα
  let r := structureMap E p pK n
  let j := familyPrimitiveMap p pK n b
  let f := T.projection n
  have : Flat f := (componentPrimitive_finite_flat K N T.tame T.fine T.point p n).2
  have : IsFinite f := (componentPrimitive_finite_flat K N T.tame T.fine T.point p n).1
  have : SmoothOfRelativeDimension 1 T.baseMap := component_smooth K N T.tame T.fine T.point
  have : Smooth T.baseMap := SmoothOfRelativeDimension.smooth 1 T.baseMap
  have : IsLocallyNoetherian T.base := LocallyOfFiniteType.isLocallyNoetherian T.baseMap
  have hs : s ≫ T.baseMap = 𝟙 S := componentSection_base T α hα
  have : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id T.baseMap s hs
  have H : IsPullback j r f s := familyPrimitiveMap_isPullback p pK n b
  have : IsIso (fromGeneratorOpen E p pK n) := isIso_fromGeneratorOpen E p pK hOrd n
  have : Etale r := by
    apply (MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
      (fromGeneratorOpen E p pK n) r).mp
    unfold r
    rw [fromGeneratorOpen_structureMap]
    exact (generatorStructureMap_of_isGeometricallyOrdinary E p pK hOrd n).2.1
  have : IsFinite r := (IgusaPrimitiveDivisor.finite_flat E p pK n).1
  obtain ⟨z, hz, hz0⟩ := Scheme.exists_preimage_of_isPullback H x (closedPoint K) hx
  let t := (pointEquivClosedPoint r).symm ⟨z, by
    have : IsLocallyArtinian (primitiveIdeal E p pK n).subscheme :=
      IsLocallyArtinian.of_locallyQuasiFinite r
    exact isClosed_discrete _⟩
  have ht : t.val (closedPoint K) = z :=
    congrArg Subtype.val ((pointEquivClosedPoint r).apply_symm_apply _)
  have hsection : (t.val ≫ j) ≫ f ≫ T.baseMap = 𝟙 S := by
    calc
      (t.val ≫ j) ≫ f ≫ T.baseMap = (t.val ≫ (j ≫ f)) ≫ T.baseMap := by
        simp only [Category.assoc]
      _ = ((t.val ≫ r) ≫ s) ≫ T.baseMap := by simp only [H.w, Category.assoc]
      _ = 𝟙 S := by rw [t.property, Category.id_comp, hs]
  let sepAt (w : T.positive n) : Prop :=
    letI := (f.stalkMap w).hom.toAlgebra
    letI : IsLocalHom (algebraMap (T.base.presheaf.stalk (f w)) ((T.positive n).presheaf.stalk w)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap w).hom)
    Algebra.IsSeparable (ResidueField (T.base.presheaf.stalk (f w)))
      (ResidueField ((T.positive n).presheaf.stalk w))
  have htj : (t.val ≫ j) (closedPoint K) = j z := by rw [Scheme.Hom.comp_apply, ht]
  have hSep0 : sepAt ((t.val ≫ j) (closedPoint K)) :=
    isSeparable_stalkResidue_of_rational_section f T.baseMap (t.val ≫ j) hsection (closedPoint K)
  have hSep : sepAt (j z) := htj ▸ hSep0
  have hmax := IgusaOrdinaryPointDVR.map_maximalIdeal_eq_of_etale_fibre f s j r H z
  have hEt : (f.stalkMap (j z)).hom.FormallyUnramified := by
    let := (f.stalkMap (j z)).hom.toAlgebra
    have : IsLocalHom (algebraMap (T.base.presheaf.stalk (f (j z)))
        ((T.positive n).presheaf.stalk (j z))) :=
      inferInstanceAs (IsLocalHom (f.stalkMap (j z)).hom)
    have : Algebra.EssFiniteType (T.base.presheaf.stalk (f (j z)))
        ((T.positive n).presheaf.stalk (j z)) := f.essFiniteType_stalkMap_toAlgebra (j z)
    have : Algebra.IsSeparable (ResidueField (T.base.presheaf.stalk (f (j z))))
        (ResidueField ((T.positive n).presheaf.stalk (j z))) := hSep
    exact RingHom.formallyUnramified_algebraMap.mpr (Algebra.FormallyUnramified.of_map_maximalIdeal hmax)
  rw [← hz]
  exact (Scheme.Hom.etaleAt_iff_stalkMap f (j z)).mpr ⟨Flat.stalkMap f _, hEt⟩

/-- The actual proper absolute forgetful map is étale at every point above an
ordinary geometric point of the tame component. -/
theorem lemma71_etale_at_ordinary
    {E : EllipticCurveGeom (Spec (.of K))} (hOrd : IsGeometricallyOrdinary E p)
    (α : MarkAt E N)
    (hα : classifyFullLevel (X := markedObject E) α (closedPoint K) ∈ connectedComponent T.point)
    (w : properCover T n)
    (hw : properProjection T n w =
      (tameCompactification T).j (componentSection T α hα (closedPoint K))) :
    ∃ U : (properCover T n).Opens, w ∈ U ∧ Etale (U.ι ≫ properProjection T n) := by
  have : IsFinite (T.projection n) := (componentPrimitive_finite_flat K N T.tame T.fine T.point p n).1
  have : SmoothOfRelativeDimension 1 T.baseMap := component_smooth K N T.tame T.fine T.point
  have : Smooth T.baseMap := SmoothOfRelativeDimension.smooth 1 T.baseMap
  have : IsLocallyNoetherian T.base := LocallyOfFiniteType.isLocallyNoetherian T.baseMap
  have : IsNoetherian (properBase T) := isNoetherian_of_finiteType (tameCompactification T).p
  exact normalization_etale_at_of_etale_at T.baseMap (T.projection n) (tameCompactification T).j
    _ (fun x hx ↦ lemma71_etale_at_ordinary_affine T n hOrd α hα x hx) w hw
    (properPrimitiveCover_finite K N T.tame T.fine p
      T.model.equation T.model.supersingular T.marking n)

end Marked

#print axioms lemma71_etale_at_ordinary_affine
#print axioms lemma71_etale_at_ordinary

end
end Paper63
