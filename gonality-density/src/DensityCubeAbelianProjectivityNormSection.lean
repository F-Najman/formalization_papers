import DensityCubeAbelianProjectivityNormOpen
import DensityCubeAbelianProjectivityAmpleness
import DensityCubeCartierCanonicalOpen
import DensityCubeFiniteCartierImage

/-! # The norm open as the nonvanishing locus of an actual section -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type u} [Field k] [IsAlgClosed k] (A : AbelianVariety k)
    (P : AbelianFiniteFlatParameter A)

local notation "B" => Spec (.of k)
local notation "V" => Spec (.of (Localization.Away P.denominator))
local notation "b" => Spec.algebraMap k (Localization.Away P.denominator)
local notation "W" => P.chart
local notation "p" => P.parameterMap
local notation "j" => P.immersion
local notation "G" => A.toOver
local notation "f" => (G).hom
local notation "w" => (p) ≫ (b)
local notation "Src" => (pullback (w) (f) : Scheme)
local notation "Tgt" => (pullback (b) (f) : Scheme)

private theorem smooth_parameterStructure : Smooth (b) := by
  rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @Smooth)]
  have hLoc : Algebra.Smooth (MvPolynomial (Fin P.dimension) k) (Localization.Away P.denominator) :=
    Algebra.Smooth.of_isLocalization_Away P.denominator
  exact RingHom.smooth_algebraMap.mpr
    (Algebra.Smooth.comp k (MvPolynomial (Fin P.dimension) k) (Localization.Away P.denominator))

private theorem surjective_abelianParameterMultiplication [LocallyOfFiniteType (w)] :
    Surjective (abelianParameterMultiplication A P) := by
  have hJacob : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace (w)
  have hne := P.nonempty
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty : (Set.univ : Set W).Nonempty)
    isOpen_univ.isLocallyClosed
  let u := (pointEquivClosedPoint (w)).symm ⟨x, hx⟩
  let t : 𝟙_ (Over B) ⟶ G :=
    Over.homMk (u.val ≫ (j)) (by rw [Category.assoc, P.commutes]; exact u.property)
  have hr : productPointSlice (w) (f) u.val u.property ≫ abelianParameterMultiplication A P =
      (leftTranslation t).hom.left := abelianParameterMultiplication_comp_slice A P u.val u.property
  have : IsIso (leftTranslation t).hom.left :=
    inferInstanceAs (IsIso (((Over.forget _).mapIso (leftTranslation t)).hom))
  have hs : Surjective (leftTranslation t).hom.left := inferInstance
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨z, hz⟩ := hs.surj a
  refine ⟨(productPointSlice (w) (f) u.val u.property) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, hr, hz]

/-- There is a single line bundle with section on the actual parameter product, whose
nonvanishing locus consists of the fibres where every translated point avoids the chosen boundary. -/
theorem exists_abelianParameter_section_nonvanishingLocus_eq_normOpen
    {U : A.toScheme.Opens} (hU : IsAffineOpen U) (hne : (U : Set A.toScheme).Nonempty) :
    ∃ (L : InvertibleSheaf (Tgt)) (s : Γ(L.obj, ⊤)),
      L.obj.nonvanishingLocus s = abelianParameterNormOpen A P U := by
  have := P.nonempty
  have := P.affine
  have := P.isOpenImmersion_immersion
  have := P.parameterMap_finite
  have := P.parameterMap_surjective
  have : IsIntegral W := isIntegral_of_isOpenImmersion (j)
  have : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion (j)
  have : IsDomain (Localization.Away P.denominator) :=
    IsLocalization.Away.isDomain _ P.denominator_ne_zero
  have hs := smooth_parameterStructure A P
  have hiSrc : IsIntegral (Src) := inferInstance
  have hiTgt : IsIntegral (Tgt) := inferInstance
  have hN : IsLocallyNoetherian (Src) := inferInstance
  have hNT : IsLocallyNoetherian (Tgt) := inferInstance
  have hc : CompactSpace (Src) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst (w) (f))
  have hNoether : IsNoetherian (Src) := ⟨⟩
  let g := pullback.fst (b) (f) ≫ (b)
  have hgs : Smooth g := inferInstanceAs (Smooth (pullback.fst (b) (f) ≫ (b)))
  have hft : LocallyOfFiniteType g := inferInstance
  letI (y : Tgt) : UniqueFactorizationMonoid ((Tgt).presheaf.stalk y) := by
    have := isRegularLocalRing_stalk_of_smooth g y
    exact uniqueFactorizationMonoid_of_regularLocalRing _
  let q := abelianParameterProjection A P
  let m := abelianParameterMultiplication A P
  have hq : IsFinite q := isFinite_abelianParameterProjection A P
  have hsurj : Surjective q := MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_cubeBaseChangeMap (f) (p) rfl).flip inferInstance
  have hdom : IsSchemeTheoreticallyDominant q := IsSchemeTheoreticallyDominant.of_isDominant q
  have hm : Surjective m := surjective_abelianParameterMultiplication A P
  let D := Scheme.IdealSheafData.vanishingIdeal
    ⟨(U : Set A.toScheme)ᶜ, U.isOpen.isClosed_compl⟩
  have hD : D.IsEffectiveCartier := affineComplement_isEffectiveCartier_abelianVariety A hU hne
  obtain ⟨E, hE, hSupp⟩ := exists_cartier_support_eq_finite_image g q (hD.comap_of_isDominant m)
  obtain ⟨L, s, hs⟩ := exists_section_nonvanishing_eq_compl_cartier_support hE
  refine ⟨L, s, SetLike.coe_injective ?_⟩
  rw [hs, hSupp]
  have hPre : ((D.comap m).support : Set (Src)) = (m ⁻¹ᵁ U : Set (Src))ᶜ := by
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
    rfl
  rw [hPre]
  rfl

#print axioms exists_abelianParameter_section_nonvanishingLocus_eq_normOpen

end
end GonalityDensity
