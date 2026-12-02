import Paper63DensitySandwichReflection
import Paper63DensitySandwichEffectivity
import DensityPicardPerfectFieldDescent
import Theorem11ArithmeticPicard
import Theorem11PencilField
import SporadicLifts

/-! # The Frey inequality in Equation (1.1) -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization

namespace Paper63

noncomputable section

local notation "S" => Spec (CommRingCat.of ℚ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Frey's lower bound on the minimum density degree. Infinitely many closed points
of degree `d` imply a rational pencil of degree at most `2*d`. -/
theorem rationalGonality_le_twice_degree_of_infinite
    {C : Scheme} (f : C ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree f d).Infinite) :
    fieldMorphismGonality f ≤ 2 * d := by
  classical
  by_contra! hbelow
  let : C.Over S := ⟨f⟩
  have : IsProper (C ↘ S) := inferInstanceAs (IsProper f)
  have : SmoothOfRelativeDimension 1 (C ↘ S) := inferInstanceAs (SmoothOfRelativeDimension 1 f)
  have : GeometricallyIntegral (C ↘ S) := inferInstanceAs (GeometricallyIntegral f)
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : C.IsCurveOver ℚ := Scheme.IsCurveOver.of_smooth ℚ C
  have : Smooth (C ↘ S) := SmoothOfRelativeDimension.smooth 1 _
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian ℚ C
  let (x : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (x : C)) :=
    isDiscreteValuationRing_stalk_of_smooth ℚ x
  obtain ⟨π, hπ, hπOver⟩ := exists_finite_to_projectiveLine_of_isCurveOver ℚ C
  let : IsFinite π := hπ
  let : π.IsOver S := hπOver
  let : ∀ n : ℤ, HasPicardComponent (C ↘ S) n :=
    fun n ↦ Theorem11.hasPicardComponent_of_perfectField π n
  let : HasPicardScheme (C ↘ S) := hasPicardScheme_of_represented_degree_components π
  obtain ⟨J, ⟨rJ⟩⟩ := exists_picardComponentZeroAbelianScheme_over_perfectField π
  let e := (picardComponentRepresentableBy (C ↘ S) 0).uniqueUpToIso rJ
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  have : GeometricallyIntegral J.toOver.hom := Smooth.geometricallyIntegral _
  have : IsProper (picardComponent (C ↘ S) 0).hom := by
    rw [← Over.w e.hom]
    infer_instance
  have : GeometricallyIntegral (picardComponent (C ↘ S) 0).hom := by
    rw [← Over.w e.hom]
    infer_instance
  obtain ⟨H, rH⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine π d
  let r := rH.some
  have : IsProper H.hom := isProper_singleDegreeDivisorRepresentative (C ↘ S) d r
  let β := effectiveDivisorAbelMorphism (C ↘ S) r
  have : IsSeparated (picardScheme (C ↘ S)).hom :=
    TauCeti.AlgebraicGeometry.isSeparated_of_grpObj (picardScheme (C ↘ S))
  have : IsProper (β.left ≫ (picardScheme (C ↘ S)).hom) :=
    Over.w β ▸ inferInstanceAs (IsProper H.hom)
  have : IsProper β.left := IsProper.of_comp _ (picardScheme (C ↘ S)).hom
  have hW : IsClosed (Set.range β.left) := β.left.isClosedMap.isClosed_range
  have hPts : Set.range (closedPointPicardPoint (k := ℚ) (X := C) (d := d)) ⊆ Set.range β.left := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := exists_effectiveAbelPoint_of_closedPoint x r
    refine ⟨v.left (IsLocalRing.closedPoint ℚ), ?_⟩
    change (v ≫ effectiveDivisorAbelMorphism (C ↘ S) r).left (IsLocalRing.closedPoint ℚ) = _
    rw [hv]
    rfl
  have hInf : Infinite (ClosedPointsOfDegree (k := ℚ) (X := C) d) :=
    Set.infinite_coe_iff.mpr hinf
  obtain ⟨x, y, hxy, haW⟩ := exists_closedPoint_reflection_mem hInf hW hPts
  let a := (closedPointPicardSection x * closedPointPicardSection x) * (closedPointPicardSection y)⁻¹
  let D := closedPointDivisor x
  let E := closedPointDivisor y
  let hdim := Scheme.IsCurveOver.coheight_le_one (k := ℚ) (X := C)
  let divisorClass : SchemeWeilDivisor C →+ Additive (LineBundleClass C) :=
    { toFun := fun G ↦ Additive.ofMul (SchemeWeilDivisor.toLineBundleClass hdim G)
      map_zero' := congrArg Additive.ofMul (SchemeWeilDivisor.toLineBundleClass_zero hdim)
      map_add' := fun G K ↦ congrArg Additive.ofMul (SchemeWeilDivisor.toLineBundleClass_add hdim G K) }
  let picardClassOf := (picardSheafPoints.ofLineBundleClass (C ↘ S)).comp divisorClass
  have hsec (z : ClosedPointsOfDegree (k := ℚ) (X := C) d) :
      (picardSchemeRepresentableBy (C ↘ S)).homEquiv (closedPointPicardSection z) =
        picardClassOf (closedPointDivisor z) :=
    (picardSchemeRepresentableBy (C ↘ S)).homEquiv.apply_symm_apply (closedPointPicardClass z)
  have ha : (picardSchemeRepresentableBy (C ↘ S)).homEquiv a = picardClassOf (D + D - E) := by
    dsimp only [a]
    rw [picardSchemeRepresentableBy_homEquiv_mul, picardSchemeRepresentableBy_homEquiv_mul,
      picardSchemeRepresentableBy_homEquiv_inv, hsec x, hsec y]
    change picardClassOf D + picardClassOf D + -picardClassOf E = picardClassOf (D + D - E)
    simp only [map_add, map_neg, sub_eq_add_neg]
  obtain ⟨B, hB, hLin⟩ := exists_equivalentEffective_of_abelRange r (D + D - E) a ha haW
  have hD : 0 ≤ D := WeilDivisor.ofPoint_nonneg _
  have hE : 0 ≤ E := WeilDivisor.ofPoint_nonneg _
  have hDdeg : SchemeWeilDivisor.relativeDegree (C ↘ S) D = d := closedPointDivisor_degree x
  have hEdeg : SchemeWeilDivisor.relativeDegree (C ↘ S) E = d := closedPointDivisor_degree y
  have hTriv := finiteDimensional_cohomology_one_trivial_of_smooth ℚ C
  have hBdeg : SchemeWeilDivisor.relativeDegree (C ↘ S) B = (d : ℤ) := by
    rw [SchemeWeilDivisor.relativeDegree_eq_of_linearlyEquivalent ℚ hdim hLin,
      map_sub, map_add, hDdeg, hEdeg]
    omega
  have hL : divisorClass B = divisorClass (D + D - E) :=
    congrArg Additive.ofMul ((SchemeWeilDivisor.toLineBundleClass_eq_iff hdim).mpr hLin)
  have hclass : divisorClass (B + E) = divisorClass (D + D) := by
    rw [map_add, hL, map_sub, sub_add_cancel]
  have hγ : (2 * d : ℤ) < gonality ℚ C.functionField := by exact_mod_cast hbelow
  have hEq : B + E = D + D :=
    lineBundleClass_injOn_low_degree_effective (k := ℚ) (X := C)
      ⟨add_nonneg hB hE, by rw [map_add, hBdeg, hEdeg]; omega⟩
      ⟨add_nonneg hD hD, by rw [map_add, hDdeg]; omega⟩
      (Additive.ofMul.injective hclass)
  let x₀ : CodimensionOnePoint C :=
    ⟨x.val, coheight_eq_of_isClosed_of_smoothOfRelativeDimension (C ↘ S) x.property.1⟩
  let y₀ : CodimensionOnePoint C :=
    ⟨y.val, coheight_eq_of_isClosed_of_smoothOfRelativeDimension (C ↘ S) y.property.1⟩
  have hx₀y₀ : x₀ ≠ y₀ := fun h ↦ hxy (Subtype.ext (congrArg (fun z : CodimensionOnePoint C ↦ z.val) h))
  have hcoeff := congrArg (fun G : SchemeWeilDivisor C ↦ WeilDivisor.coeff G y₀) hEq
  change WeilDivisor.coeff (B + WeilDivisor.ofPoint y₀) y₀ =
    WeilDivisor.coeff (WeilDivisor.ofPoint x₀ + WeilDivisor.ofPoint x₀) y₀ at hcoeff
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self,
    WeilDivisor.coeff_ofPoint_of_ne hx₀y₀.symm, add_zero] at hcoeff
  have hBcoeff := WeilDivisor.coeff_nonneg hB y₀
  omega

end
end Paper63

#print axioms Paper63.rationalGonality_le_twice_degree_of_infinite
