import DensityMordellLangLinearProjectiveChartOver
import DensityMordellLangMordellWeilFromTwists
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section


variable {k L : Type u} [Field k] [Field L] [Algebra k L] {N : ℕ} {σ : Type u}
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

private def reindexBasisEquiv (e : I ≃ σ) :
    _root_.SymmetricAlgebra k V ≃ₐ[k] MvPolynomial σ k :=
  (basisEquiv).trans (MvPolynomial.renameEquiv k e)

private def reindexedSymmetricPolynomialGradedHom (e : I ≃ σ) :
    H →+*ᵍ MvPolynomial.homogeneousSubmodule σ k where
  toRingHom := (reindexBasisEquiv (k := k) e).toRingHom
  map_mem {d} {x} hx := by
    apply (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    change (MvPolynomial.rename e ((basisEquiv) x)).IsHomogeneous d
    apply (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff e.injective).mpr
    exact (_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k V b d x).mpr hx

/-- View the polynomial projective embedding through its native finite
linear coordinate space, using the specified coordinate order. -/
def polynomialProjToFinLinear (e : I ≃ σ) :
    Proj (MvPolynomial.homogeneousSubmodule σ k) ⟶ P :=
  Proj.map (reindexedSymmetricPolynomialGradedHom (k := k) e)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (reindexBasisEquiv (k := k) e).surjective)

private theorem reindexBasisEquiv_coordinate (e : I ≃ σ) (i : I) :
    reindexBasisEquiv (k := k) e (lin (b i)) = X (e i) := by
  change MvPolynomial.rename e ((basisEquiv) (lin (b i))) = _
  rw [_root_.SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.rename_X]

private def reindexedLinearEval (e : I ≃ σ) (a : σ → L) : _root_.SymmetricAlgebra k V →ₐ[k] L :=
  (MvPolynomial.aeval a).comp (reindexBasisEquiv e).toAlgHom

private theorem reindexedLinearEval_coordinate (e : I ≃ σ) (a : σ → L) (i : I) :
    reindexedLinearEval e a (lin (b i)) = a (e i) := by
  change (MvPolynomial.aeval a) (reindexBasisEquiv e (lin (b i))) = a (e i)
  rw [reindexBasisEquiv_coordinate, MvPolynomial.aeval_X]

private theorem reindexedLinearEval_isUnit (e : I ≃ σ) (a : σ → L) (i : I) (hi : a (e i) ≠ 0) :
    IsUnit ((reindexedLinearEval (k := k) e a).toRingHom (lin (b i))) := by
  change IsUnit (reindexedLinearEval (k := k) e a (lin (b i)))
  rw [reindexedLinearEval_coordinate]
  exact isUnit_iff_ne_zero.mpr hi

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private theorem reindexedLinearPoint_eq_fromSections (e : I ≃ σ) (a : σ → L) (ha : a ≠ 0)
    (ht : (HomogeneousIdeal.irrelevant H).toIdeal.map (reindexedLinearEval (k := k) e a).toRingHom = ⊤) :
    polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToFinLinear (k := k) e =
      Proj.fromOfGlobalSections H ((Scheme.ΓSpecIso (.of L)).inv.hom.comp (reindexedLinearEval e a).toRingHom)
        (by rw [← Ideal.map_map, ht, Ideal.map_top]) := by
  unfold polynomialProjectivePointOver polynomialProjToFinLinear
  rw [Proj.fromOfGlobalSections_map]
  rfl
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Composing a polynomial extension point with the linear projective model
preserves the evaluation of homogeneous chart fractions. -/
theorem appLE_reindexedLinearProjectivePointOver_awayToSection
    (e : I ≃ σ) (a : σ → L) (ha : a ≠ 0) (i : I) (hi : a (e i) ≠ 0)
    (z : Away H (lin (b i)))
    (h : ⊤ ≤ (polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToFinLinear (k := k) e) ⁻¹ᵁ
      standardFormChart (k := k) i) :
    (polynomialProjectivePointOver a ha ≫ polynomialProjToFinLinear (k := k) e).appLE
        (standardFormChart (k := k) i) ⊤ h (Proj.awayToSection H (lin (b i)) z) =
      (Scheme.ΓSpecIso (.of L)).inv (Away.lift H (reindexedLinearEval (k := k) e a).toRingHom
        (reindexedLinearEval_isUnit e a i hi) z) := by
  let φ := (reindexedLinearEval (k := k) e a).toRingHom
  have hi' : IsUnit (φ (lin (b i))) := isUnit_iff_ne_zero.mpr (by
    change reindexedLinearEval e a (lin (b i)) ≠ 0
    rwa [reindexedLinearEval_coordinate])
  have hTop : (HomogeneousIdeal.irrelevant H).toIdeal.map φ = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem φ
      (HomogeneousIdeal.mem_irrelevant_of_mem H (one_pos : 0 < (1 : ℕ)) (variable_degreeOne i))) hi'
  let t := Spec.map (CommRingCat.ofHom (Away.lift H φ hi'))
  let j := Proj.awayι H (lin (b i)) (variable_degreeOne i) one_pos
  have he : polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToFinLinear (k := k) e = t ≫ j :=
    (reindexedLinearPoint_eq_fromSections e a ha hTop).trans
      (Proj.fromOfGlobalSections_Spec_eq_awayLift φ hTop one_pos (variable_degreeOne i) hi')
  have hj : ⊤ ≤ j ⁻¹ᵁ Proj.basicOpen H (lin (b i)) := by
    simpa only [← Proj.opensRange_awayι H (lin (b i)) (variable_degreeOne i) one_pos] using
      (le_of_eq j.preimage_opensRange.symm)
  have hn := j.appLE_ΓSpecIso_hom_naturality
    (CommRingCat.ofHom (Away.lift H φ hi')) he hj h
  have hM : Proj.awayToSection H (lin (b i)) ≫
      (polynomialProjectivePointOver a ha ≫ polynomialProjToFinLinear (k := k) e).appLE (Proj.basicOpen H (lin (b i))) ⊤ h =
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
theorem appLE_reindexedLinearProjectivePointOver_coordinatePower
    (e : I ≃ σ) (a : σ → L) (ha : a ≠ 0) (i j : I) (hi : a (e i) ≠ 0) (d : ℕ)
    (h : ⊤ ≤ (polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToFinLinear (k := k) e) ⁻¹ᵁ
      standardFormChart (k := k) i) :
    (polynomialProjectivePointOver a ha ≫ polynomialProjToFinLinear (k := k) e).appLE
        (standardFormChart (k := k) i) ⊤ h
        (homogeneousFormChartRatio i (projectiveCoordinatePower d j)) =
      (Scheme.ΓSpecIso (.of L)).inv (a (e j) ^ d / a (e i) ^ d) := by
  unfold homogeneousFormChartRatio
  rw [appLE_reindexedLinearProjectivePointOver_awayToSection e a ha i hi,
    Away.lift_mk, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  congr 1
  change ((reindexedLinearEval (k := k) e a) (lin (b j) ^ d)) * (((reindexedLinearEval (k := k) e a) (lin (b i))) ^ d)⁻¹ = _
  rw [map_pow, reindexedLinearEval_coordinate, reindexedLinearEval_coordinate, div_eq_mul_inv]


set_option backward.isDefEq.respectTransparency false in
/-- The projective comparison identifies the two standard coordinate
opens with the same coordinate index. -/
theorem preimage_standardFormChart_polynomialProjToFinLinear (e : I ≃ σ) (i : I) :
    polynomialProjToFinLinear (k := k) e ⁻¹ᵁ standardFormChart (k := k) i =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k) (X (e i)) := by
  unfold polynomialProjToFinLinear
  rw [Proj.map_preimage_basicOpen]
  congr 1
  exact reindexBasisEquiv_coordinate e i

set_option backward.isDefEq.respectTransparency false in
theorem coordinate_ne_zero_of_reindexedLinearProjectivePointOver_mem_chart
    (e : I ≃ σ) (a : σ → L) (ha : a ≠ 0) (i : I)
    (h : ⊤ ≤ (polynomialProjectivePointOver (k := k) a ha ≫ polynomialProjToFinLinear (k := k) e) ⁻¹ᵁ
      standardFormChart (k := k) i) : a (e i) ≠ 0 := by
  rw [Scheme.Hom.comp_preimage, preimage_standardFormChart_polynomialProjToFinLinear] at h
  have hp := h (show IsLocalRing.closedPoint L ∈ (⊤ : (Spec (.of L)).Opens) from trivial)
  have he := (polynomialProjectivePointOver_mem_basicOpen_iff a ha (one_pos : 0 < (1 : ℕ))
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k (e i)))).mp hp
  simpa only [MvPolynomial.aeval_X] using he


theorem isClosedImmersion_polynomialProjToFinLinear (e : I ≃ σ) :
    IsClosedImmersion (polynomialProjToFinLinear (k := k) e) :=
  Proj.isClosedImmersion_map _ _ (reindexBasisEquiv (k := k) e).surjective

set_option backward.isDefEq.respectTransparency false in
theorem polynomialProjToFinLinear_over (e : I ≃ σ) :
    polynomialProjToFinLinear (k := k) e ≫ TauCeti.SymmetricAlgebra.projToSpec k V =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) := by
  rw [polynomialProjToFinLinear, projToSpec_def, ← Proj.toSpecCoeff_def]
  apply Proj.map_toSpecCoeff
  intro r
  apply Subtype.ext
  exact (reindexBasisEquiv (k := k) e).commutes r


set_option backward.isDefEq.respectTransparency false in
/-- The projective comparison preserves the actual degree-one
polarization, so the chosen symmetric embedding is the same input to the
arithmetic and geometric frame constructions. -/
theorem pullback_twist_polynomialProjToFinLinear (e : I ≃ σ) :
    LineBundleClass.pullback (polynomialProjToFinLinear (k := k) e)
      (LineBundleClass.mk (projectiveTwistingLine k N 1)) =
    LineBundleClass.mk (polynomialProjectiveTwist k σ 1) := by
  let f := reindexedSymmetricPolynomialGradedHom (k := k) e
  let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f (reindexBasisEquiv (k := k) e).surjective
  let g := Proj.map f hf
  change LineBundleClass.pullback g _ = _
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  refine ⟨eqToIso (InvertibleSheaf.pullback_obj_obj g _) ≪≫ ?_⟩
  exact Proj.pullbackTwistingSheafIso f hf (_root_.SymmetricAlgebra.ι k V)
    (ι_mem_homogeneousSubmodule k V)
    (iSup_basicOpen_ι_eq_top k V id (by simp)) 1

/-- Any homogeneous polynomial in the original coordinates defines a
native section of the same degree, with the same projective nonvanishing
locus under the chosen coordinate comparison. -/
theorem exists_native_form_of_projective_polynomial (e : I ≃ σ)
    (Q : MvPolynomial σ k) {d : ℕ} (hQ : Q.IsHomogeneous d) :
    ∃ F : H d, polynomialProjToFinLinear (k:=k) e ⁻¹ᵁ Proj.basicOpen H F.val =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k) Q := by
  let g := reindexedSymmetricPolynomialGradedHom (k:=k) e
  obtain ⟨x,hx⟩ := (reindexBasisEquiv (k:=k) e).surjective Q
  change g x = Q at hx
  refine ⟨DirectSum.decompose H x d,?_⟩
  rw [polynomialProjToFinLinear,Proj.map_preimage_basicOpen]
  apply congrArg (Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k))
  change g (DirectSum.decompose H x d) = Q
  rw [g.map_directSumDecompose,hx,DirectSum.decompose_of_mem_same _ hQ]

end
end GonalityDensity

#print axioms GonalityDensity.appLE_reindexedLinearProjectivePointOver_coordinatePower
#print axioms GonalityDensity.coordinate_ne_zero_of_reindexedLinearProjectivePointOver_mem_chart

#print axioms GonalityDensity.pullback_twist_polynomialProjToFinLinear
