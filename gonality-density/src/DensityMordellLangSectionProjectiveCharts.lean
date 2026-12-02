import DensityMordellLangSectionProjectiveMap
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Affine charts of the projective map from sections

On the inverse image of a coordinate chart the map on regular
functions sends every homogeneous ratio to the corresponding ratio
of the original sections. Surjective coordinate evaluations on a
cover by affine denominator opens make the projective map an immersion.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Opposite HomogeneousLocalization MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry TauCeti.MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
variable {I : Type u} (L : InvertibleSheaf X) (s : I → Γ(L.obj, ⊤))

local notation "H" => MvPolynomial.homogeneousSubmodule I k
local notation "S" => Spec (CommRingCat.of k)

private theorem mem_grade_X (i : I) : MvPolynomial.X i ∈ H 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k i)

private theorem equiv_specMap_injective {U : X.Opens} {R : CommRingCat.{u}}
    {a b : R ⟶ Γ(X, U)}
    (h : U.toSpecΓ ≫ Spec.map a = U.toSpecΓ ≫ Spec.map b) : a = b := by
  have ht := congrArg Scheme.Hom.appTop h
  simp only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality_assoc] at ht
  apply (cancel_mono U.topIso.inv).mp
  apply (cancel_epi (Scheme.ΓSpecIso R).hom).mp
  simpa only [Category.assoc] using ht

variable (hCover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

private theorem denom_preimage (i : I) :
    L.obj.nonvanishingLocus (s i) ≤
      sectionProjectiveMap (k := k) L s hCover ⁻¹ᵁ Proj.basicOpen H (MvPolynomial.X i) :=
  (sectionProjectiveMap_preimage (k := k) L s hCover i).ge

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the generated projective map is the spectral map of the normalized
degree-zero evaluation, after applying the coordinate chart isomorphism. -/
theorem sectionProjectiveMap_resLE_chart (i : I) :
    let U := L.obj.nonvanishingLocus (s i)
    let D := Proj.basicOpen H (MvPolynomial.X i)
    (sectionProjectiveMap (k := k) L s hCover).resLE D U (denom_preimage L s hCover i) ≫
        (Proj.basicOpenIsoSpec H (MvPolynomial.X i) (mem_grade_X (k := k) i) one_pos).hom =
      U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift H (sectionRatioEval (k := k) L s i le_rfl)
        (sectionRatioEval_denom (k := k) L s i le_rfl ▸ isUnit_one))) := by
  dsimp only
  apply (cancel_mono (Proj.awayι H (MvPolynomial.X i) (mem_grade_X (k := k) i) one_pos)).mp
  simp only [Category.assoc, Proj.awayι, Iso.hom_inv_id_assoc,
    Scheme.Hom.resLE_comp_ι, ι_sectionProjectiveMap]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Regular functions on the coordinate chart pull back by normalized evaluation. -/
theorem sectionProjectiveMap_appLE_awayToSection (i : I) :
    let U := L.obj.nonvanishingLocus (s i)
    let D := Proj.basicOpen H (MvPolynomial.X i)
    Proj.awayToSection H (MvPolynomial.X i) ≫
        (sectionProjectiveMap (k := k) L s hCover).appLE D U (denom_preimage L s hCover i) =
      CommRingCat.ofHom (Away.lift H (sectionRatioEval (k := k) L s i le_rfl)
        (sectionRatioEval_denom (k := k) L s i le_rfl ▸ isUnit_one)) := by
  dsimp only
  apply equiv_specMap_injective
  rw [Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE, Category.assoc]
  exact sectionProjectiveMap_resLE_chart (k := k) L s hCover i

set_option backward.isDefEq.respectTransparency false in
theorem sectionProjectiveMap_appLE_ratio (i j : I) :
    let g := sectionProjectiveMap (k := k) L s hCover
    let U := L.obj.nonvanishingLocus (s i)
    let D := Proj.basicOpen H (MvPolynomial.X i)
    g.appLE D U (denom_preimage L s hCover i)
      (Proj.awayToSection H (MvPolynomial.X i) (awayXRatio i j)) =
      sectionRatio L (s i) (s j) (U := U) le_rfl := by
  dsimp only
  have h := ConcreteCategory.congr_hom (sectionProjectiveMap_appLE_awayToSection (k := k) L s hCover i)
    (awayXRatio (R := k) i j)
  have hDenom := sectionRatioEval_denom (k := k) L s i le_rfl
  have hEval := DFunLike.congr_fun
    (RingHom.lift_comp_aeval_awayXRatio (sectionRatioEval (k := k) L s i le_rfl) i hDenom)
    (MvPolynomial.X j)
  rw [← CommRingCat.comp_apply, h]
  change (Away.lift H (sectionRatioEval (k := k) L s i le_rfl) _) (awayXRatio i j) = _
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, aeval_X, sectionRatioEval_coord] using hEval

set_option backward.isDefEq.respectTransparency false in
/-- If some affine denominator charts cover the source and their normalized coordinates
generate the affine coordinate rings, the projective map is an immersion. -/
theorem isImmersion_sectionProjectiveMap_of_affine_generators {J : Type*}
    (c : J → I) (hDenom : ⨆ j, L.obj.nonvanishingLocus (s (c j)) = ⊤)
    (hAff : ∀ j, IsAffineOpen (L.obj.nonvanishingLocus (s (c j))))
    (hSurj : ∀ j, Function.Surjective (sectionRatioEval (k := k) L s (c j) le_rfl)) :
    IsImmersion (sectionProjectiveMap (k := k) L s hCover) := by
  let f := sectionProjectiveMap (k := k) L s hCover
  let D (j : J) := Proj.basicOpen H (MvPolynomial.X (c j))
  apply IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsImmersion) D
  · rintro y ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hDenom.symm ▸ Opens.mem_top x)
    apply Opens.mem_iSup.mpr ⟨j, ?_⟩
    rw [← Scheme.Hom.mem_preimage, sectionProjectiveMap_preimage (k := k)]
    exact hj
  · intro j
    let i := c j
    let U := L.obj.nonvanishingLocus (s i)
    have hU : f ⁻¹ᵁ D j = U := sectionProjectiveMap_preimage (k := k) L s hCover i
    have hAffU : IsAffineOpen U := hAff j
    have : IsAffine U.toScheme := hAffU
    have hIso : IsIso U.toSpecΓ := by
      rw [Scheme.Opens.toSpecΓ]
      infer_instance
    let q := CommRingCat.ofHom (Away.lift H (sectionRatioEval (k := k) L s i le_rfl)
      (sectionRatioEval_denom (k := k) L s i le_rfl ▸ isUnit_one))
    have hq : IsClosedImmersion (Spec.map q) :=
      IsClosedImmersion.spec_of_surjective q (RingHom.lift_surjective_of_eval_surjective
        _ i (sectionRatioEval_denom (k := k) L s i le_rfl) (hSurj j))
    have hEq : f.resLE (D j) U hU.ge ≫
        (Proj.basicOpenIsoSpec H (MvPolynomial.X i) (mem_grade_X (k := k) i) one_pos).hom =
      U.toSpecΓ ≫ Spec.map q :=
      sectionProjectiveMap_resLE_chart (k := k) L s hCover i
    have hi : IsClosedImmersion (f.resLE (D j) U hU.ge) := by
      rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion
        _ (Proj.basicOpenIsoSpec H (MvPolynomial.X i) (mem_grade_X (k := k) i) one_pos).hom,
        hEq]
      infer_instance
    rw [← Scheme.Hom.resLE_eq_morphismRestrict,
      Scheme.Hom.resLE_congr (e₁ := rfl) (e₂ := hU) (P := @IsImmersion)]
    infer_instance

end
end GonalityDensity

#print axioms GonalityDensity.sectionProjectiveMap_appLE_ratio
#print axioms GonalityDensity.isImmersion_sectionProjectiveMap_of_affine_generators
