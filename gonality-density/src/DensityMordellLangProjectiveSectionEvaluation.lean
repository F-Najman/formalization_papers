import DensityMordellLangProjectiveZeroLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! # Evaluating homogeneous sections at polynomial projective points -/

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {ι : Type u}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "PGrad" => MvPolynomial.homogeneousSubmodule ι k
local notation "PProj" => Proj PGrad

private theorem variable_degreeOne (i : ι) : (X i : MvPolynomial ι k) ∈ PGrad 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i)

section Chart

variable (i : ι)

local notation "g" => (X i : MvPolynomial ι k)
local notation "U" => Proj.basicOpen PGrad g
local notation "j" => Proj.awayι PGrad g (variable_degreeOne i) one_pos

set_option backward.isDefEq.respectTransparency false in
private theorem awayToSection_comp_appLE (h : ⊤ ≤ j ⁻¹ᵁ U) :
    Proj.awayToSection PGrad g ≫ Scheme.Hom.appLE j U ⊤ h = (Scheme.ΓSpecIso _).inv := by
  have := (Proj.basicOpenIsoAway PGrad g (variable_degreeOne i) one_pos).isIso_hom
  rw [Proj.basicOpenIsoAway_hom] at this
  rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
  refine IsIso.eq_inv_of_inv_hom_id ?_
  rw [← cancel_mono (U).topIso.inv]
  simp only [Category.assoc, Category.id_comp]
  rw [← Proj.basicOpenToSpec_app_top, ← Proj.basicOpenIsoSpec_hom PGrad g (variable_degreeOne i) one_pos,
    Scheme.Hom.app_eq_appLE]
  refine (Scheme.Hom.appLE_comp_appLE _ j _ ⊤ _ h le_rfl).trans ?_
  simp only [Proj.awayι, Iso.hom_inv_id_assoc]
  rfl

end Chart

set_option backward.isDefEq.respectTransparency false in
/-- In the standard chart, the pullback of a homogeneous fraction is its ordinary
evaluation in the coordinate vector. -/
theorem appLE_polynomialProjectivePointOver_awayToSection
    (a : ι → L) (ha : a ≠ 0) (i : ι) (hi : a i ≠ 0)
    (z : Away PGrad (X i))
    (h : ⊤ ≤ polynomialProjectivePointOver (k := k) a ha ⁻¹ᵁ Proj.basicOpen PGrad (X i)) :
    (polynomialProjectivePointOver a ha).appLE (Proj.basicOpen PGrad (X i)) ⊤ h
        (Proj.awayToSection PGrad (X i) z) =
      (Scheme.ΓSpecIso (.of L)).inv (Away.lift PGrad (aeval a).toRingHom
        (isUnit_iff_ne_zero.mpr (by simpa using hi)) z) := by
  let φ : MvPolynomial ι k →+* L := (aeval a).toRingHom
  have hi' : IsUnit (φ (X i)) := isUnit_iff_ne_zero.mpr (by simpa [φ] using hi)
  have hTop : (HomogeneousIdeal.irrelevant PGrad).toIdeal.map φ = ⊤ := by
    have hX : (X i : MvPolynomial ι k) ∈ (HomogeneousIdeal.irrelevant PGrad).toIdeal := by
      rw [irrelevant_eq_span_X]
      exact Ideal.subset_span (Set.mem_range_self i)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem φ hX) hi'
  let t := Spec.map (CommRingCat.ofHom (Away.lift PGrad φ hi'))
  let j := Proj.awayι PGrad (X i) (variable_degreeOne i) one_pos
  have he : polynomialProjectivePointOver a ha = t ≫ j :=
    Proj.fromOfGlobalSections_Spec_eq_awayLift φ hTop one_pos (variable_degreeOne i) hi'
  have hj : ⊤ ≤ j ⁻¹ᵁ Proj.basicOpen PGrad (X i) := by
    simpa only [← Proj.opensRange_awayι PGrad (X i) (variable_degreeOne i) one_pos] using
      (le_of_eq j.preimage_opensRange.symm)
  have hn := j.appLE_ΓSpecIso_hom_naturality
    (CommRingCat.ofHom (Away.lift PGrad φ hi')) he hj h
  have hM : Proj.awayToSection PGrad (X i) ≫
      (polynomialProjectivePointOver a ha).appLE (Proj.basicOpen PGrad (X i)) ⊤ h =
      CommRingCat.ofHom (Away.lift PGrad φ hi') ≫ (Scheme.ΓSpecIso (.of L)).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso (.of L)).hom).mp
    rw [Category.assoc, hn]
    calc
      _ = ((Proj.awayToSection PGrad (X i) ≫ j.appLE (Proj.basicOpen PGrad (X i)) ⊤ hj) ≫
          (Scheme.ΓSpecIso _).hom) ≫ CommRingCat.ofHom (Away.lift PGrad φ hi') := by
        simp only [Category.assoc]
      _ = _ := by
        rw [awayToSection_comp_appLE i, Iso.inv_hom_id, Category.id_comp]
        simp
  exact ConcreteCategory.congr_hom hM z

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the homogeneous section indexed by a form gives ordinary evaluation divided by
the chosen coordinate to the appropriate power, in one common fibre trivialization. -/
theorem exists_projectiveSectionEvaluation_generator
    (a : ι → L) (ha : a ≠ 0) (i : ι) (hi : a i ≠ 0) (d : ℕ) :
    let q := polynomialProjectivePointOver (k := k) a ha
    let F := Proj.twistingSheaf PGrad (d : ℤ)
    ∃ gen : Γ((pullback q).obj F, ⊤), gen ≠ 0 ∧ ∀ r : PGrad d,
      q.pullbackSectionsLE F ⊤ ⊤ q.preimage_top.ge
        (Proj.toTwistingSheaf PGrad (rfl : (d : ℤ) = d) ⊤ r) =
        (Scheme.ΓSpecIso (.of L)).inv (aeval a r.val / a i ^ d) • gen := by
  dsimp only
  let q := polynomialProjectivePointOver (k := k) a ha
  let F := Proj.twistingSheaf PGrad (d : ℤ)
  let U := Proj.basicOpen PGrad (X i)
  have hU : ⊤ ≤ q ⁻¹ᵁ U := by
    intro x _
    rw [Subsingleton.elim x (IsLocalRing.closedPoint L)]
    exact (polynomialProjectivePointOver_mem_basicOpen_iff a ha one_pos (variable_degreeOne i)).mpr
      (by simpa using hi)
  let b := Proj.twistingSheaf.chartGenerator (d : ℤ) (X i) (variable_degreeOne i) U le_rfl
  refine ⟨q.pullbackSectionsLE F U ⊤ hU b, ?_, fun r ↦ ?_⟩
  · have hx (i : ι) : (X i : MvPolynomial ι k) ∈ PGrad 1 := variable_degreeOne i
    have hTop := Proj.iSup_basicOpen_eq_top PGrad (X : ι → MvPolynomial ι k)
      (irrelevant_eq_span_X ι k).le
    have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible PProj F :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top X hx hTop _
    intro hZero
    have hLocus := q.nonvanishingLocus_pullbackSectionsLE hU b
    rw [hZero, nonvanishingLocus_zero] at hLocus
    change ⊥ = ⊤ ⊓ q ⁻¹ᵁ (Proj.twistingSheaf PGrad (d : ℤ)).nonvanishingLocus
      (Proj.twistingSheaf.chartGenerator (d : ℤ) (X i) (variable_degreeOne i) U le_rfl) at hLocus
    rw [Proj.twistingSheaf.nonvanishingLocus_chartGenerator, inf_eq_left.mpr hU] at hLocus
    exact (bot_ne_top : (⊥ : (Spec (.of L)).Opens) ≠ ⊤) hLocus
  · have hEq := q.pullbackSectionsLE_map F ⊤ ⊤ q.preimage_top.ge (homOfLE (le_top : U ≤ ⊤)) hU
      (Proj.toTwistingSheaf PGrad (rfl : (d : ℤ) = d) ⊤ r)
    rw [Proj.res_toTwistingSheaf] at hEq
    rw [← hEq, Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator d r (variable_degreeOne i)]
    rw [LinearMap.map_smulₛₗ]
    change q.appLE U ⊤ hU (Proj.awayToSection PGrad (X i) _) • _ = _
    congr 1
    rw [appLE_polynomialProjectivePointOver_awayToSection a ha i hi,
      Away.lift_mk, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    simp [div_eq_mul_inv]

#print axioms exists_projectiveSectionEvaluation_generator

#print axioms appLE_polynomialProjectivePointOver_awayToSection

end
end GonalityDensity
