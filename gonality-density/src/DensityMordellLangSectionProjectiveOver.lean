import DensityMordellLangSectionProjectiveMap

/-!
# The projective map from sections is over the base field
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Opposite HomogeneousLocalization MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
variable {I : Type u} (L : InvertibleSheaf X) (s : I → Γ(L.obj, ⊤))

local notation "H" => MvPolynomial.homogeneousSubmodule I k
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
private theorem toSpecΓ_comp_baseRing (U : X.Opens) :
    U.toSpecΓ ≫ Spec.map ((X.baseRingToStructurePresheaf k).app (op U)) =
      U.ι ≫ (X ↘ S) := by
  have hTop : (⊤ : (Spec (CommRingCat.of k)).Opens).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv =
      (⊤ : (Spec (CommRingCat.of k)).Opens).ι := by
    rw [Scheme.Opens.toSpecΓ_top, Category.assoc, ← Scheme.isoSpec_Spec_inv,
      Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Spec.map_comp,
    ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE, Category.assoc, hTop,
    Scheme.Hom.resLE_comp_ι]

set_option backward.isDefEq.respectTransparency false in
private theorem sectionProjectiveChart_toSpecCoeff {U : X.Opens} (i : I)
    (hi : U ≤ L.obj.nonvanishingLocus (s i)) :
    sectionProjectiveChart (k := k) L s i hi ≫ Proj.toSpecCoeff H =
      U.ι ≫ (X ↘ S) := by
  unfold sectionProjectiveChart
  simp only [Category.assoc, Proj.awayι_toSpecCoeff]
  rw [← Spec.map_comp]
  rw [← toSpecΓ_comp_baseRing (k := k) U]
  congr 2
  apply CommRingCat.hom_ext
  ext r
  have hv : IsUnit (sectionRatioEval (k := k) L s i hi (MvPolynomial.X i)) :=
    (sectionRatioEval_denom (k := k) L s i hi) ▸ isUnit_one
  change Away.lift H (sectionRatioEval (k := k) L s i hi) hv
      (algebraMap k (Away H (MvPolynomial.X i)) r) = _
  change Away.lift H (sectionRatioEval (k := k) L s i hi) hv
      (algebraMap (H 0) _ (algebraMap k (H 0) r)) = _
  rw [Away.lift_algebraMap]
  change sectionRatioEval (k := k) L s i hi (MvPolynomial.C r) = _
  simp [sectionRatioEval]

set_option backward.isDefEq.respectTransparency false in
/-- The morphism constructed from sections respects the ground-field morphism. -/
theorem sectionProjectiveMap_isOver (hCover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    (sectionProjectiveMap (k := k) L s hCover).IsOver S := by
  constructor
  let U (i : I) := L.obj.nonvanishingLocus (s i)
  let 𝒰 := X.openCoverOfIsOpenCover U (.mk hCover)
  apply 𝒰.hom_ext
  intro i
  change I at i
  change (U i).ι ≫ sectionProjectiveMap (k := k) L s hCover ≫ Proj.toSpecCoeff H =
    (U i).ι ≫ (X ↘ S)
  rw [← Category.assoc, ι_sectionProjectiveMap]
  exact sectionProjectiveChart_toSpecCoeff (k := k) L s i le_rfl

end
end GonalityDensity

#print axioms GonalityDensity.sectionProjectiveMap_isOver
