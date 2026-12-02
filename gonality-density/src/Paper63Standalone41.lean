import DensityClosedPointAbel
import DensityMordellLangArithmeticPointedHeight
import DensityPicardPerfectFieldDescent
import Lemma42AbelGeometric
import Theorem11ArithmeticPicard
import Theorem11PencilField

/-! # Paper 63, Lemma 4.1 for every smooth projective geometrically integral rational curve -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj ModObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization

namespace Paper63

noncomputable section

local notation "S" => Spec (CommRingCat.of ℚ)
local notation "Sbar" => Over.mk (Spec.algebraMap ℚ (AlgebraicClosure ℚ))

variable {C : Scheme.{0}} (f : C ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma 4.1 of version 1. In degree strictly below geometric gonality, infinitely
many closed points of that degree give a rational translate of a positive-dimensional
abelian subvariety of the Jacobian. Its rational points are dense, and each point of
the translate over the algebraic closure has exactly one effective divisor in its class.

The Picard and degree-divisor representatives are constructed in the proof. The
effective locus is the image of the Abel map into the degree-`d` component. -/
theorem paper63_lemma41 (d : ℕ) (hd : d < Lemma42.geometricGonality f)
    (hinf : ({x : C | IsClosed ({x} : Set C) ∧ f.residueDegree x = d}).Infinite) :
    ∃ (hP : HasPicardScheme f) (h₀ : HasPicardComponent f 0)
      (hD : HasPicardComponent f (d : ℤ)) (H : Over S)
      (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H),
      letI := hP
      letI := h₀
      letI := hD
      let J := picardComponent f 0
      let P := picardComponent f (d : ℤ)
      let rP := picardComponentRepresentableBy f (d : ℤ)
      let β := effectiveDivisorComponentAbelMorphism f r rP
      ∃ (A : AbelianVariety ℚ) (i : A.toOver ⟶ J) (a : 𝟙_ (Over S) ⟶ P),
        let α := i ≫ orbitMap J a
        IsMonHom i ∧ IsClosedImmersion i.left ∧ 0 < A.dim ∧
        Dense (rationalPointSet A.toOver) ∧ Set.range α.left ⊆ Set.range β.left ∧
        ∀ y : Sbar ⟶ A.toOver,
          ∃! D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op Sbar),
            effectiveDivisorPicardClass f D = (rP.homEquiv (y ≫ α)).val := by
  let : C.Over S := ⟨f⟩
  have : IsProper (C ↘ S) := inferInstanceAs (IsProper f)
  have : SmoothOfRelativeDimension 1 (C ↘ S) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 f)
  have : GeometricallyIntegral (C ↘ S) := inferInstanceAs (GeometricallyIntegral f)
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : C.IsCurveOver ℚ := Scheme.IsCurveOver.of_smooth ℚ C
  have : Smooth (C ↘ S) := SmoothOfRelativeDimension.smooth 1 _
  let (x : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (x : C)) :=
    isDiscreteValuationRing_stalk_of_smooth ℚ x
  obtain ⟨π, hπ, hπOver⟩ := exists_finite_to_projectiveLine_of_isCurveOver ℚ C
  let : IsFinite π := hπ
  let : π.IsOver S := hπOver
  let hDeg (n : ℤ) := Theorem11.hasPicardComponent_of_perfectField π n
  let : ∀ n : ℤ, HasPicardComponent (C ↘ S) n := hDeg
  let : ∀ n : ℤ, HasPicardComponent f n := hDeg
  let hP := hasPicardScheme_of_represented_degree_components π
  let : HasPicardScheme (C ↘ S) := hP
  let : HasPicardScheme f := hP
  obtain ⟨J, ⟨rJ⟩⟩ := exists_picardComponentZeroAbelianScheme_over_perfectField π
  let e := (picardComponentRepresentableBy f 0).uniqueUpToIso rJ
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  have : GeometricallyIntegral J.toOver.hom := Smooth.geometricallyIntegral _
  have : IsProper (picardComponent (C ↘ S) 0).hom := by
    change IsProper (picardComponent f 0).hom
    rw [← Over.w e.hom]
    infer_instance
  have : GeometricallyIntegral (picardComponent (C ↘ S) 0).hom := by
    change GeometricallyIntegral (picardComponent f 0).hom
    rw [← Over.w e.hom]
    infer_instance
  obtain ⟨H, rH⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine π d
  let r := rH.some
  have : IsProper H.hom := isProper_singleDegreeDivisorRepresentative (C ↘ S) d r
  have : IsSeparated (picardScheme f).hom :=
    TauCeti.AlgebraicGeometry.isSeparated_of_grpObj (picardScheme f)
  have hClosed : IsClosedImmersion (effectiveDivisorAbelMorphism f r).left :=
    Lemma42.isClosedImmersion_abel_of_lt_geometricGonality f r hd
  have : IsClosedImmersion (effectiveDivisorAbelMorphism (C ↘ S) r).left := hClosed
  have hdQ : d < gonality ℚ C.functionField :=
    hd.trans_le (fieldMorphismGonality_le_of_isPullback
      (IsPullback.of_hasPullback (Spec.algebraMap ℚ (AlgebraicClosure ℚ)) f).flip)
  have hInf : Infinite (ClosedPointsOfDegree (k := ℚ) (X := C) d) :=
    Set.infinite_coe_iff.mpr hinf
  have hW : Set.range (closedPointPicardPoint (k := ℚ) (X := C) (d := d)) ⊆
      Set.range (effectiveDivisorAbelMorphism (C ↘ S) r).left := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := exists_effectiveAbelPoint_of_closedPoint x r
    refine ⟨v.left (IsLocalRing.closedPoint ℚ), ?_⟩
    change (v ≫ effectiveDivisorAbelMorphism (C ↘ S) r).left (IsLocalRing.closedPoint ℚ) = _
    rw [hv]
    rfl
  obtain ⟨A, i, a, hiGrp, hiClosed, hDim, hDense, hImage, hLifts⟩ :=
    exists_rational_abelian_translate_with_unique_abel_lifts
      (X := C) (numberField_mordellLangRationalCosetCover _) hdQ hInf r hW
  let q := C ↘ S
  let jd := picardComponentι q (d : ℤ)
  let rP := picardComponentRepresentableBy q (d : ℤ)
  let β := effectiveDivisorComponentAbelMorphism q r rP
  let α := i ≫ orbitMap (picardComponent q 0) a
  have hβ : β ≫ jd = effectiveDivisorAbelMorphism q r := by
    apply (picardSchemeRepresentableBy q).homEquiv.injective
    rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
      ← Category.id_comp (effectiveDivisorAbelMorphism q r), homEquiv_comp_effectiveDivisorAbelMorphism]
    rw [← homEquiv_comp_effectiveDivisorComponentAbelMorphism q r rP (𝟙 H), Category.id_comp]
  have hJd : IsClosedImmersion jd.left :=
    isClosedImmersion_picardComponentι_of_finite_to_projectiveLine π (d : ℤ)
  refine ⟨hP, hDeg 0, hDeg (d : ℤ), H, r, A, i, a, hiGrp, hiClosed, hDim, hDense, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, rfl⟩ := hx
    have hz : jd.left (α.left z) ∈ Set.range (effectiveDivisorAbelMorphism q r).left :=
      hImage ⟨z, by
        change (i ≫ orbitMap (picardComponent q 0) a ≫ jd).left z = _
        rw [← Category.assoc]
        rfl⟩
    obtain ⟨w, hw⟩ := hz
    refine ⟨w, jd.left.isClosedEmbedding.injective ?_⟩
    change (β ≫ jd).left w = jd.left (α.left z)
    rw [hβ, hw]
  · intro y
    have : IsReduced (Sbar).left := inferInstanceAs (IsReduced (Spec (.of (AlgebraicClosure ℚ))))
    change ∃! D : (relativeEffectiveCartierDegreeSubfunctor q d).toFunctor.obj (op Sbar),
      effectiveDivisorPicardClass q D = (rP.homEquiv (y ≫ α)).val
    have h := hLifts Sbar y
    simpa only [← Category.assoc, picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
      α, rP, jd, q] using h

end
end Paper63

#print axioms Paper63.paper63_lemma41
