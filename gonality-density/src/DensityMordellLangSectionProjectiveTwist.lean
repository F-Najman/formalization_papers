import DensityMordellLangSectionProjectiveCharts
import DensityMordellLangPolynomialTwistingLine
import DensityMordellLangLineRatioGluing

/-!
# The degree-one twisting line of the generated projective map

The pulled-back coordinate sections have precisely the same basis
opens and transition functions as the generating sections. The
degree-one twisting line therefore pulls back to the original line.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Opposite HomogeneousLocalization MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry TauCeti.MvPolynomial
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
variable {I : Type u} (L : InvertibleSheaf X) (s : I → Γ(L.obj, ⊤))

local notation "H" => MvPolynomial.homogeneousSubmodule I k
local notation "D[" i "]" => Proj.basicOpen H (MvPolynomial.X i)
local notation "P" => Proj H

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialCoordinateSection_restrict_ratio (i j : I) :
    (polynomialTwistingLine k I).obj.presheaf.map (homOfLE (show D[i] ≤ ⊤ from le_top)).op
      (polynomialCoordinateSection k I j) =
    Proj.awayToSection H (MvPolynomial.X i) (awayXRatio i j) •
      (polynomialTwistingLine k I).obj.presheaf.map (homOfLE (show D[i] ≤ ⊤ from le_top)).op
        (polynomialCoordinateSection k I i) := by
  dsimp only [polynomialCoordinateSection, polynomialTwistingLine]
  rw [Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf]
  have hi := Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one
    (MvPolynomial.X i) (polynomialCoord_mem_grade_one k I i) D[i] le_rfl
  rw [hi]
  exact Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1
    ⟨MvPolynomial.X j, polynomialCoord_mem_grade_one k I j⟩ (polynomialCoord_mem_grade_one k I i)

variable (hCover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the projective hyperplane class along the generated
projective map is the class of the generating line. -/
theorem pullback_polynomialTwistingLine_sectionProjectiveMap :
    LineBundleClass.pullback (sectionProjectiveMap (k := k) L s hCover)
        (LineBundleClass.mk (polynomialTwistingLine k I)) = LineBundleClass.mk L := by
  let g := sectionProjectiveMap (k := k) L s hCover
  let T := polynomialTwistingLine k I
  let K := (InvertibleSheaf.pullback g).obj T
  let E : (Scheme.Modules.pullback g).obj T.obj ≅ K.obj :=
    (eqToIso (InvertibleSheaf.pullback_obj_obj g T)).symm
  let t (i : I) : Γ(K.obj, ⊤) :=
    E.hom.app ⊤ (g.pullbackSectionsLE T.obj ⊤ ⊤ (by simp) (polynomialCoordinateSection k I i))
  have hOpen (i : I) : L.obj.nonvanishingLocus (s i) = K.obj.nonvanishingLocus (t i) := by
    have h := nonvanishingLocus_hom_app E
      (g.pullbackSectionsLE T.obj ⊤ ⊤ (by simp) (polynomialCoordinateSection k I i))
    change K.obj.nonvanishingLocus (t i) = _ at h
    rw [g.nonvanishingLocus_pullbackSectionsLE, nonvanishingLocus_polynomialCoordinateSection,
      top_inf_eq, sectionProjectiveMap_preimage] at h
    exact h.symm
  have hRatioFull (i j : I) :
      let U := L.obj.nonvanishingLocus (s i)
      sectionRatio L (s i) (s j) (U := U) le_rfl =
        sectionRatio K (t i) (t j) (U := U) (hOpen i).le := by
    dsimp only
    let U := L.obj.nonvanishingLocus (s i)
    let p : U ⟶ ⊤ := homOfLE le_top
    have hU : U ≤ g ⁻¹ᵁ D[i] := (sectionProjectiveMap_preimage (k := k) L s hCover i).ge
    have hRest (j : I) : K.obj.presheaf.map p.op (t j) = E.hom.app U
        (g.pullbackSectionsLE T.obj D[i] U hU
          (T.obj.presheaf.map (homOfLE (show D[i] ≤ ⊤ from le_top)).op (polynomialCoordinateSection k I j))) := by
      have hNat (v : Γ((Scheme.Modules.pullback g).obj T.obj, ⊤)) :
          K.obj.presheaf.map p.op (E.hom.app ⊤ v) =
            E.hom.app U (((Scheme.Modules.pullback g).obj T.obj).presheaf.map p.op v) := by
        simpa only [Scheme.Modules.mapPresheaf_app, unop_op] using
          (E.hom.mapPresheaf.naturality_apply p.op v).symm
      change K.obj.presheaf.map p.op (E.hom.app ⊤ _) = _
      rw [hNat, Scheme.Hom.presheaf_map_pullbackSectionsLE,
        Scheme.Hom.pullbackSectionsLE_map]
    apply eq_sectionRatio
    rw [hRest, hRest]
    have hCoord := sectionProjectiveMap_appLE_ratio (k := k) L s hCover i j
    change g.appLE D[i] U hU (Proj.awayToSection H (MvPolynomial.X i) (awayXRatio i j)) = _ at hCoord
    rw [← hCoord, polynomialCoordinateSection_restrict_ratio (k := k) i j, map_smulₛₗ, Hom.app_smul]
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  change Nonempty (K.obj ≅ L.obj)
  have hi : Nonempty (L.obj ≅ K.obj) := nonempty_iso_of_sectionRatios_eq s t hCover hOpen
    (fun i j V h => by
      have eqV := congrArg (X.presheaf.map (homOfLE h).op) (hRatioFull i j)
      simpa only [sectionRatio_restrict] using eqV)
  obtain ⟨iso⟩ := hi
  exact ⟨iso.symm⟩

end
end GonalityDensity

#print axioms GonalityDensity.pullback_polynomialTwistingLine_sectionProjectiveMap
