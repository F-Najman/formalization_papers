import DensityMordellLangProjectiveSectionEvaluation
import DensityMordellLangAuxiliaryFrameCharts
import DensityMordellLangPolynomialLinearHeight

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra

namespace GonalityDensity

universe u

noncomputable section


variable {k L : Type} [Field k] [Field L] [Algebra k L] {N : ℕ}
local notation "I" => Fin (N + 1)
local notation "V" => (I → k)
local notation "H" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k V
local notation "P" => Proj H
local notation "lin" => _root_.SymmetricAlgebra.ι k V
local notation "b" => Pi.basisFun k I
local notation "basisEquiv" => _root_.SymmetricAlgebra.equivMvPolynomial b
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem variable_degreeOne (i : I) : lin (b i) ∈ H 1 :=
  ι_mem_homogeneousSubmodule k V (b i)

private def linearEval (a : I → L) : _root_.SymmetricAlgebra k V →ₐ[k] L :=
  (MvPolynomial.aeval a).comp (basisEquiv).toAlgHom

private theorem linearEval_coordinate (a : I → L) (i : I) :
    linearEval a (lin (b i)) = a i := by
  change (MvPolynomial.aeval a) ((basisEquiv) (lin (b i))) = a i
  rw [_root_.SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.aeval_X]

private theorem linearEval_isUnit (a : I → L) (i : I) (hi : a i ≠ 0) :
    IsUnit ((linearEval (k := k) a).toRingHom (lin (b i))) := by
  change IsUnit (linearEval (k := k) a (lin (b i)))
  rw [linearEval_coordinate]
  exact isUnit_iff_ne_zero.mpr hi

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private theorem linearPoint_eq_fromSections (a : I → L) (ha : a ≠ 0)
    (ht : (HomogeneousIdeal.irrelevant H).toIdeal.map (linearEval (k := k) a).toRingHom = ⊤) :
    polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToLinear k I =
      Proj.fromOfGlobalSections H ((Scheme.ΓSpecIso (.of L)).inv.hom.comp (linearEval a).toRingHom)
        (by rw [← Ideal.map_map, ht, Ideal.map_top]) := by
  unfold polynomialProjectivePointOver polynomialProjToLinear
  rw [Proj.fromOfGlobalSections_map]
  rfl
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
theorem awayToSection_comp_appLE_of_awayι {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (G : ℕ → σ) [GradedRing G] (g : A) (hg : g ∈ G 1)
    (h : ⊤ ≤ (Proj.awayι G g hg one_pos) ⁻¹ᵁ Proj.basicOpen G g) :
    let j := Proj.awayι G g hg one_pos
    let U := Proj.basicOpen G g

    Proj.awayToSection G g ≫ Scheme.Hom.appLE j U ⊤ h = (Scheme.ΓSpecIso _).inv := by
  dsimp only
  let j := Proj.awayι G g hg one_pos
  let U := Proj.basicOpen G g
  have := (Proj.basicOpenIsoAway G g hg one_pos).isIso_hom
  rw [Proj.basicOpenIsoAway_hom] at this
  rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
  refine IsIso.eq_inv_of_inv_hom_id ?_
  rw [← cancel_mono (U).topIso.inv]
  simp only [Category.assoc, Category.id_comp]
  rw [← Proj.basicOpenToSpec_app_top, ← Proj.basicOpenIsoSpec_hom G g hg one_pos,
    Scheme.Hom.app_eq_appLE]
  refine (Scheme.Hom.appLE_comp_appLE _ j _ ⊤ _ h le_rfl).trans ?_
  dsimp only [j, U]
  simp only [Proj.awayι, Iso.hom_inv_id_assoc]
  rfl


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Composing a polynomial extension point with the linear projective model
preserves the evaluation of homogeneous chart fractions. -/
theorem appLE_linearProjectivePointOver_awayToSection
    (a : I → L) (ha : a ≠ 0) (i : I) (hi : a i ≠ 0)
    (z : Away H (lin (b i)))
    (h : ⊤ ≤ (polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToLinear k I) ⁻¹ᵁ
      standardFormChart (k := k) i) :
    (polynomialProjectivePointOver a ha ≫ polynomialProjToLinear k I).appLE
        (standardFormChart (k := k) i) ⊤ h (Proj.awayToSection H (lin (b i)) z) =
      (Scheme.ΓSpecIso (.of L)).inv (Away.lift H (linearEval (k := k) a).toRingHom
        (linearEval_isUnit a i hi) z) := by
  let φ := (linearEval (k := k) a).toRingHom
  have hi' : IsUnit (φ (lin (b i))) := isUnit_iff_ne_zero.mpr (by
    change linearEval a (lin (b i)) ≠ 0
    rwa [linearEval_coordinate])
  have hTop : (HomogeneousIdeal.irrelevant H).toIdeal.map φ = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem φ
      (HomogeneousIdeal.mem_irrelevant_of_mem H (one_pos : 0 < (1 : ℕ)) (variable_degreeOne i))) hi'
  let t := Spec.map (CommRingCat.ofHom (Away.lift H φ hi'))
  let j := Proj.awayι H (lin (b i)) (variable_degreeOne i) one_pos
  have he : polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToLinear k I = t ≫ j :=
    (linearPoint_eq_fromSections a ha hTop).trans
      (Proj.fromOfGlobalSections_Spec_eq_awayLift φ hTop one_pos (variable_degreeOne i) hi')
  have hj : ⊤ ≤ j ⁻¹ᵁ Proj.basicOpen H (lin (b i)) := by
    simpa only [← Proj.opensRange_awayι H (lin (b i)) (variable_degreeOne i) one_pos] using
      (le_of_eq j.preimage_opensRange.symm)
  have hn := j.appLE_ΓSpecIso_hom_naturality
    (CommRingCat.ofHom (Away.lift H φ hi')) he hj h
  have hM : Proj.awayToSection H (lin (b i)) ≫
      (polynomialProjectivePointOver a ha ≫ polynomialProjToLinear k I).appLE (Proj.basicOpen H (lin (b i))) ⊤ h =
      CommRingCat.ofHom (Away.lift H φ hi') ≫ (Scheme.ΓSpecIso (.of L)).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso (.of L)).hom).mp
    rw [Category.assoc, hn]
    calc
      _ = ((Proj.awayToSection H (lin (b i)) ≫ j.appLE (Proj.basicOpen H (lin (b i))) ⊤ hj) ≫
          (Scheme.ΓSpecIso _).hom) ≫ CommRingCat.ofHom (Away.lift H φ hi') := by
        simp only [Category.assoc]
      _ = _ := by
        rw [awayToSection_comp_appLE_of_awayι H (lin (b i)) (variable_degreeOne i) hj, Iso.inv_hom_id, Category.id_comp]
        simp
  exact ConcreteCategory.congr_hom hM z



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The projective pure-power section has chart value given by the
corresponding power of the ratio of coordinates of the extension point. -/
theorem appLE_linearProjectivePointOver_coordinatePower
    (a : I → L) (ha : a ≠ 0) (i j : I) (hi : a i ≠ 0) (d : ℕ)
    (h : ⊤ ≤ (polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToLinear k I) ⁻¹ᵁ
      standardFormChart (k := k) i) :
    (polynomialProjectivePointOver a ha ≫ polynomialProjToLinear k I).appLE
        (standardFormChart (k := k) i) ⊤ h
        (homogeneousFormChartRatio i (projectiveCoordinatePower d j)) =
      (Scheme.ΓSpecIso (.of L)).inv (a j ^ d / a i ^ d) := by
  unfold homogeneousFormChartRatio
  rw [appLE_linearProjectivePointOver_awayToSection a ha i hi,
    Away.lift_mk, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  congr 1
  change ((linearEval (k := k) a) (lin (b j) ^ d)) * (((linearEval (k := k) a) (lin (b i))) ^ d)⁻¹ = _
  rw [map_pow, linearEval_coordinate, linearEval_coordinate, div_eq_mul_inv]


set_option backward.isDefEq.respectTransparency false in
/-- The projective comparison identifies the two standard coordinate
opens with the same coordinate index. -/
theorem preimage_standardFormChart_polynomialProjToLinear (i : I) :
    polynomialProjToLinear k I ⁻¹ᵁ standardFormChart (k := k) i =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule I k) (X i) := by
  unfold polynomialProjToLinear
  rw [Proj.map_preimage_basicOpen]
  congr 1
  change (basisEquiv) (lin (b i)) = X i
  exact _root_.SymmetricAlgebra.equivMvPolynomial_ι_apply _ _

set_option backward.isDefEq.respectTransparency false in
theorem coordinate_ne_zero_of_linearProjectivePointOver_mem_chart
    (a : I → L) (ha : a ≠ 0) (i : I)
    (h : ⊤ ≤ (polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToLinear k I) ⁻¹ᵁ
      standardFormChart (k := k) i) : a i ≠ 0 := by
  rw [Scheme.Hom.comp_preimage, preimage_standardFormChart_polynomialProjToLinear] at h
  have hp := h (show IsLocalRing.closedPoint L ∈ (⊤ : (Spec (.of L)).Opens) from trivial)
  have he := (polynomialProjectivePointOver_mem_basicOpen_iff a ha (one_pos : 0 < (1 : ℕ))
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k i))).mp hp
  simpa only [MvPolynomial.aeval_X] using he

end
end GonalityDensity

#print axioms GonalityDensity.appLE_linearProjectivePointOver_awayToSection

#print axioms GonalityDensity.appLE_linearProjectivePointOver_coordinatePower

#print axioms GonalityDensity.coordinate_ne_zero_of_linearProjectivePointOver_mem_chart
