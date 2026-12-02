import GonalityFiniteProjectiveDVR
import DensityPicardRelativeDivisorOpen
import TauCeti.AlgebraicGeometry.CartierDivisor.Effectivity
import TauCeti.AlgebraicGeometry.CartierDivisor.WeilComparison
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LineBundle
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree

/-!
# Effective Cartier divisors carrying gonal pencils
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open GonalitySpecialization

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Field

variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

/-- The effective pole divisor of a gonal function has the claimed rank and at least two
independent sections of its associated line bundle. -/
theorem exists_effectiveCartier_gonality_and_two_sections :
    letI : C.Over (Spec (.of K)) := ⟨c⟩
    ∃ (I : C.IdealSheafData) (hI : I.IsEffectiveCartier),
      (∀ s : Spec (.of K), (I.subschemeι ≫ c).finrank s = fieldMorphismGonality c) ∧
      2 ≤ Module.finrank K (Cohomology hI.toInvertibleSheaf.dual.obj 0) := by
  let : C.Over (Spec (.of K)) := ⟨c⟩
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : IsProper (C ↘ Spec (.of K)) := inferInstanceAs (IsProper c)
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 c)
  have : C.IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have : C.IsSeparated := Scheme.IsSeparated.of_isSeparated c
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (C ↘ Spec (.of K)) := inferInstanceAs (Smooth c)
  have (x : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (x : C)) :=
    isDiscreteValuationRing_stalk_of_smooth K x
  let dim := Scheme.IsCurveOver.coheight_le_one (k := K) (X := C)
  let ex := Scheme.IsCurveOver.valuativeCriterion_existence K C
  let e := SchemeWeilDivisor.equivFunctionFieldDivisor ex dim
  obtain ⟨D, hD, hdeg, hfin⟩ := exists_nonneg_and_degree_eq_gonality_and_two_le_dim
    (Scheme.IsCurveOver.isFunctionField (k := K) (X := C))
  let A := e.symm D
  let E := SchemeWeilDivisor.equivCartierDivisor dim A
  have hA : 0 ≤ A := (SchemeWeilDivisor.equivFunctionFieldDivisor_symm_nonneg_iff ex dim).mpr hD
  have hE : E.IsEffective := (SchemeWeilDivisor.isEffective_equivCartierDivisor_iff dim _).mpr hA
  let I := hE.sectionsIdealSheaf
  let hi := hE.isEffectiveCartier_sectionsIdealSheaf
  let L := (SchemeWeilDivisor.toInvertibleSheaf dim A)
  have hEA : E.toWeilDivisor = A :=
    (SchemeWeilDivisor.equivCartierDivisor dim).symm_apply_apply A
  have hLC : LineBundleClass.mk L = E.toLineBundleClass := by
    rw [E.toLineBundleClass_eq_toWeilDivisor dim, hEA]
    rfl
  have hIL : LineBundleClass.mk hi.toInvertibleSheaf.dual = LineBundleClass.mk L := by
    rw [← LineBundleClass.inv_mk, hE.mk_toInvertibleSheaf_sectionsIdealSheaf, inv_inv, hLC]
  obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hIL
  refine ⟨I, hi, ?_, ?_⟩
  · intro s
    have (n : ℕ) : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj n) :=
      finiteDimensional_cohomology_of_smooth_of_connected K _ _
    have h := hE.eulerDegree_toLineBundleClass K s
    rw [← hLC, LineBundleClass.eulerDegree_mk] at h
    rw [InvertibleSheaf.eulerDegree_eq_relativeDegree K dim
      (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj dim A)),
      SchemeWeilDivisor.relativeDegree_equivFunctionFieldDivisor_symm ex dim D, hdeg] at h
    exact_mod_cast h.symm
  · have hL : 2 ≤ Module.finrank K (Cohomology L.obj 0) := by
      change 2 ≤ Module.finrank K (Cohomology (SchemeWeilDivisor.toInvertibleSheaf dim A).obj 0)
      rw [SchemeWeilDivisor.toInvertibleSheaf_obj,
        SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim ex dim]
      change 2 ≤ Divisor.dim (e (e.symm D))
      rwa [e.apply_symm_apply]
    exact hL.trans_eq (cohomologyBaseLinearEquivOfIso K eL.symm 0).finrank_eq

end Field

section Points

variable {S C : Scheme.{u}} (f : C ⟶ S) [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
  {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)

local notation "q" => pullback.fst g f

/-- A gonal pencil gives a field-valued point of the actual relative degree-divisor functor. -/
theorem exists_relativeGonalityDivisor_two_sections :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor f (fieldMorphismGonality q)).toFunctor.obj (op (Over.mk g)),
      letI : (pullback (Over.mk g).hom f).Over (Spec (.of K)) := ⟨q⟩
      2 ≤ Module.finrank K (Cohomology (effectiveDivisorAssociatedLineBundle f D).obj 0) := by
  let : (pullback (Over.mk g).hom f).Over (Spec (.of K)) := ⟨q⟩
  obtain ⟨I, hI, hd, hdim⟩ := exists_effectiveCartier_gonality_and_two_sections q
  have hrel : I.IsRelativeEffectiveCartier q := ⟨hI, inferInstance⟩
  let D : (relativeEffectiveCartierDegreeSubfunctor f (fieldMorphismGonality q)).toFunctor.obj
      (op (Over.mk g)) := ⟨⟨I, hrel⟩, funext hd⟩
  exact ⟨D, hdim⟩

/-- A degree-`d` point of the relative divisor functor has associated line bundle of degree `d`. -/
theorem relativeDivisorAssociatedLineBundle_eulerDegree_at_field {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk g))) :
    letI : (pullback (Over.mk g).hom f).Over (Spec (.of K)) := ⟨q⟩
    (effectiveDivisorAssociatedLineBundle f D).eulerDegree K = d := by
  let Q := pullback (Over.mk g).hom f
  let : Q.Over (Spec (.of K)) := ⟨q⟩
  have : IsProper (Q ↘ Spec (.of K)) := inferInstanceAs (IsProper q)
  have : SmoothOfRelativeDimension 1 (Q ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 q)
  have : IsIntegral Q := GeometricallyIntegral.isIntegral_of_subsingleton q
  have (n : ℕ) : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial Q).obj n) :=
    finiteDimensional_cohomology_of_smooth_of_connected K _ _
  have hrel := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property
  let hI := hrel.isEffectiveCartier
  have : IsFinite (D.val.val.subschemeι ≫ (Q ↘ Spec (.of K))) := hrel.isFinite
  have h := hI.eulerDegree_inv_mk_toInvertibleSheaf K _ (default : Spec (.of K))
  rw [LineBundleClass.inv_mk, LineBundleClass.eulerDegree_mk] at h
  exact h.trans (congrArg (fun r : Spec (.of K) → ℕ ↦ (r default : ℤ))
    (show (D.val.val.subschemeι ≫ q).finrank = fun _ ↦ d from D.property))

end Points

#print axioms exists_effectiveCartier_gonality_and_two_sections
#print axioms exists_relativeGonalityDivisor_two_sections
#print axioms relativeDivisorAssociatedLineBundle_eulerDegree_at_field

end
end GonalityDensity
