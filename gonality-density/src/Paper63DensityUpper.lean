import Paper63MinimumDensityDegree
import Theorem11PencilField
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.FieldTheory.FunctionField.Gonality.Basic

/-! # The upper bound in Paper 63, equation (1.1)

A gonality pencil over an infinite field has infinitely many rational target
points. Choose a closed point over each target point. The residue degrees
are positive and bounded by the degree of the pencil. A finite union
argument supplies a degree occurring infinitely often.
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace Paper63

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {k : Type u} [Field k]

local notation "P" => projectiveLine k
local notation "π" => (projectiveLine k ↘ Spec (CommRingCat.of k))

private theorem exists_gonality_pencil (C : Scheme.{u}) [C.Over (Spec (.of k))]
    [C.IsCurveOver k] [∀ y : CodimensionOnePoint C,
      IsDiscreteValuationRing (C.presheaf.stalk (y : C))] :
    ∃ (f : C ⟶ P) (_ : IsDominant f), IsFinite f ∧ f.IsOver (Spec (.of k)) ∧
      Module.finrank f.functionFieldMap.hom.fieldRange C.functionField =
        gonality k C.functionField := by
  let F := C.functionField
  have hF := IsCurveOver.isFunctionField (k := k) (X := C)
  obtain ⟨x, hx, hrank⟩ := exists_finrank_adjoin_eq_gonality hF
  let _ := ratFuncAlgebraOfTranscendental hx
  have := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have := hF.finiteDimensional_adjoin hx
  have := finiteDimensional_ratFuncAlgebraOfTranscendental hx
  have hX := algebraMap_ratFuncAlgebraOfTranscendental_X hx
  have hx₀ : algebraMap (RatFunc k) F RatFunc.X ≠ 0 := hX ▸ hx.ne_zero
  have hxtr : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) := hX ▸ hx
  let E := C.isoTwoChartModel hx₀ hxtr
  let j := twoChartModel.toProjectiveLine hF hx₀
  let f := E.hom ≫ j
  have : IsDominant f := inferInstanceAs (IsDominant (E.hom ≫ j))
  refine ⟨f, ‹IsDominant f›, inferInstanceAs (IsFinite (E.hom ≫ j)),
    inferInstanceAs ((E.hom ≫ j).IsOver (Spec (.of k))), ?_⟩
  have hfield (z : RatFunc k) :
      f.functionFieldMap ((projectiveLine.functionFieldEquiv k).symm z) = algebraMap (RatFunc k) F z := by
    change (E.hom ≫ j).functionFieldMap ((projectiveLine.functionFieldEquiv k).symm z) = _
    rw [Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]
    have hj := twoChartModel.functionFieldEquiv_functionFieldMap_toProjectiveLine hF hx₀ z
    have h' : j.functionFieldMap ((projectiveLine.functionFieldEquiv k).symm z) =
        (twoChartModel.functionFieldEquiv hxtr).symm (algebraMap (RatFunc k) F z) := by
      apply (twoChartModel.functionFieldEquiv hxtr).injective
      simpa only [AlgEquiv.apply_symm_apply, j] using hj
    rw [h']
    exact C.functionFieldMap_isoTwoChartModel_hom hx₀ hxtr _
  let R := f.functionFieldMap.hom.fieldRange
  let er : RatFunc k ≃+* R := (projectiveLine.functionFieldEquiv k).symm.toRingEquiv.trans
    f.functionFieldMap.hom.rangeRestrictFieldEquiv
  have hr : Module.finrank (RatFunc k) F = Module.finrank R F :=
    Algebra.finrank_eq_of_equiv_equiv er (.refl F) (RingHom.ext hfield)
  rw [← hr, ← finrank_adjoin_algebraMap_X, hX, hrank]

private theorem injective_polynomialPoint (k : Type u) [Field k] :
    Function.Injective (fun a : k ↦ projectiveLine.polynomialPoint k (RingHom.id k) 0 a
      (IsLocalRing.closedPoint k)) := by
  intro a b hab
  change projectiveLine.polynomialPoint k (RingHom.id k) 0 a (IsLocalRing.closedPoint k) =
    projectiveLine.polynomialPoint k (RingHom.id k) 0 b (IsLocalRing.closedPoint k) at hab
  simp only [projectiveLine.polynomialPoint_def, Scheme.Hom.comp_apply] at hab
  have h := (projectiveLine.polynomialChartι k 0).isOpenEmbedding.injective hab
  have he := congrArg PrimeSpectrum.asIdeal h
  change Ideal.comap (Polynomial.eval₂RingHom (RingHom.id k) a)
        (IsLocalRing.maximalIdeal k) =
      Ideal.comap (Polynomial.eval₂RingHom (RingHom.id k) b) (IsLocalRing.maximalIdeal k) at he
  have ha : Polynomial.X - Polynomial.C a ∈
      Ideal.comap (Polynomial.eval₂RingHom (RingHom.id k) a) (IsLocalRing.maximalIdeal k) := by
    simp [Ideal.mem_comap]
  rw [he] at ha
  have hba : b - a = 0 := by
    simpa [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot] using ha
  exact (sub_eq_zero.mp hba).symm

/-- A finite dominant pencil over an infinite field supplies infinitely many
closed points of some positive degree at most its generic degree. -/
theorem exists_degree_le_pencil_with_infinite_points [Infinite k] {C : Scheme.{u}}
    [IsIntegral C] (c : C ⟶ Spec (.of k)) (f : C ⟶ P)
    [IsFinite f] [IsDominant f] (hf : f ≫ π = c) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Module.finrank f.functionFieldMap.hom.fieldRange C.functionField ∧
      (SporadicLifts.pointsOfDegree c d).Infinite := by
  let m := Module.finrank f.functionFieldMap.hom.fieldRange C.functionField
  have : Flat f := f.flat_of_isDominant_of_smooth π
  have hsurj : Surjective f := surjective_of_isDominant_of_isClosed_range _ f.isClosedMap.isClosed_range
  let t (a : k) := projectiveLine.polynomialPoint k (RingHom.id k) 0 a
  let y (a : k) := t a (IsLocalRing.closedPoint k)
  have hy : Function.Injective y := injective_polynomialPoint k
  have ht (a : k) : t a ≫ π = 𝟙 _ := by
    rw [projectiveLine.polynomialPoint_over]
    change Spec.map (𝟙 (CommRingCat.of k)) = _
    simp
  have hyclosed (a : k) : IsClosed ({y a} : Set P) := isClosed_singleton_of_section (ht a)
  have hydegree (a : k) : (π).residueDegree (y a) = 1 := by
    have : IsClosedImmersion (t a) := (t a).isClosedImmersion_of_comp_eq_id (ht a)
    have h := Scheme.Hom.residueDegree_comp (t a) π (IsLocalRing.closedPoint k)
    simpa only [ht a, Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, mul_one, y] using h.symm
  have hLift (a : k) : ∃ z : C, IsClosed ({z} : Set C) ∧ f z = y a := by
    have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace π
    have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace f
    obtain ⟨z, hz, hEq⟩ := f.continuous.exists_isClosed_singleton_of_mem_range
      (hyclosed a).isLocallyClosed (hsurj.surj (y a))
    exact ⟨z, hz, hEq⟩
  choose z hzclosed hzf using hLift
  have hzdeg (a : k) : 0 < c.residueDegree (z a) ∧ c.residueDegree (z a) ≤ m := by
    rw [← hf]
    refine ⟨?_, ?_⟩
    · exact Nat.pos_of_ne_zero ((f ≫ π).residueDegree_ne_zero_of_isClosed (hzclosed a))
    · simpa only [hzf, hydegree, mul_one, m] using SporadicLifts.lift_degree_le π f (z a)
  have hz : Function.Injective z := fun a b h ↦ hy (by simpa only [hzf] using congrArg f h)
  by_contra! h
  have hfin : (⋃ d ∈ (↑(Finset.Icc 1 m) : Set ℕ), SporadicLifts.pointsOfDegree c d).Finite := by
    refine (Finset.Icc 1 m).finite_toSet.biUnion fun d hd ↦ ?_
    have hd' := Finset.mem_Icc.mp hd
    exact h d (Nat.succ_le_iff.mp hd'.1) hd'.2
  have hsubset : Set.range z ⊆ ⋃ d ∈ (↑(Finset.Icc 1 m) : Set ℕ),
      SporadicLifts.pointsOfDegree c d := by
    rintro _ ⟨a, rfl⟩
    exact Set.mem_iUnion.mpr ⟨c.residueDegree (z a), Set.mem_iUnion.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_iff.mpr (hzdeg a).1, (hzdeg a).2⟩, hzclosed a, rfl⟩⟩
  exact (Set.infinite_range_of_injective hz) (hfin.subset hsubset)

/-- Over any infinite field, some positive degree at most the gonality occurs
infinitely often on a smooth proper geometrically integral curve. -/
theorem exists_degree_le_gonality_with_infinite_points [Infinite k]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] :
    letI : C.Over (Spec (.of k)) := ⟨c⟩
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
    ∃ d : ℕ, 0 < d ∧ d ≤ gonality k C.functionField ∧
      (SporadicLifts.pointsOfDegree c d).Infinite := by
  let : C.Over (Spec (.of k)) := ⟨c⟩
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper c›
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 c›
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 c
  have : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  have : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth k (X := C)
  obtain ⟨f, hd, hfin, hOver, hdeg⟩ := exists_gonality_pencil (k := k) C
  obtain ⟨d, hpos, hle, hInf⟩ := exists_degree_le_pencil_with_infinite_points c f hOver.comp_over
  exact ⟨d, hpos, hle.trans_eq hdeg, hInf⟩

/-- The set defining the minimum density degree is nonempty for the paper's curves. -/
theorem densityDegrees_nonempty [Infinite k]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] :
    (densityDegrees c).Nonempty := by
  obtain ⟨d, hpos, -, hInf⟩ := exists_degree_le_gonality_with_infinite_points c
  exact ⟨d, hpos, hInf⟩

/-- The minimum density degree is attained and is the least positive degree
with infinitely many closed points. -/
theorem isLeast_minimumDensityDegree [Infinite k]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] :
    IsLeast (densityDegrees c) (minimumDensityDegree c) :=
  minimumDensityDegree_isLeast c (densityDegrees_nonempty c)

/-- The upper inequality in (1.1), over every infinite ground field. -/
theorem minimumDensityDegree_le_gonality [Infinite k]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] :
    letI : C.Over (Spec (.of k)) := ⟨c⟩
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
    minimumDensityDegree c ≤ gonality k C.functionField := by
  obtain ⟨d, hpos, hle, hInf⟩ := exists_degree_le_gonality_with_infinite_points c
  exact (Nat.sInf_le (s := densityDegrees c) ⟨hpos, hInf⟩).trans hle

#print axioms exists_degree_le_gonality_with_infinite_points
#print axioms densityDegrees_nonempty
#print axioms isLeast_minimumDensityDegree
#print axioms minimumDensityDegree_le_gonality

end
end Paper63
