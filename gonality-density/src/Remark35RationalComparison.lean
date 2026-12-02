import Remark35RationalEquation
import Remark35RationalTate
import SectionFiveExtension
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints

/-! Rational gonality from the marked degree-five family. -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open RationalYOneCompactification SporadicIsogenyDescent
open WeierstrassCurve.UniversalTate
open scoped Classical

namespace Remark35Rational

noncomputable section

local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance : Algebra ℚ PlaneField := AdjoinRoot.instAlgebra polynomial

private abbrev X := rationalYOne 25
private abbrev C := SectionFive.curve 25 (by decide)
private abbrev i : X ⟶ C := SectionFive.inclusion 25 (by decide)

local instance : IsIntegral X := SectionFive.rationalOpenIntegral 25 (by decide)

private def readCoefficients {K : Type} [Field K] (f : Spec (.of K) ⟶ X) : K × K :=
  ((Spec.preimage (f ≫ prod.snd ≫ UniversalTate.yOneι 25)).hom curveULift.a₁,
   (Spec.preimage (f ≫ prod.snd ≫ UniversalTate.yOneι 25)).hom curveULift.a₃)

private theorem readCoefficients_comp {K L : Type} [Field K] [Field L]
    (ψ : CommRingCat.of K ⟶ CommRingCat.of L) (g : Spec (.of K) ⟶ X) :
    readCoefficients (Spec.map ψ ≫ g) = (ψ (readCoefficients g).1, ψ (readCoefficients g).2) := by
  simp [readCoefficients, Category.assoc]

private def classifyingPoint (a b : PlaneField)
    (h : (a,b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder PlaneField 25) : Spec (.of PlaneField) ⟶ X := by
  classical
  exact prod.lift (Spec.map (CommRingCat.ofHom (algebraMap ℚ PlaneField)))
    ((UniversalTate.yOnePointsEquiv PlaneField 25).symm ⟨(a,b), h⟩)

private theorem readCoefficients_point (a b : PlaneField)
    (h : (a,b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder PlaneField 25) :
    readCoefficients (classifyingPoint a b h) = (a,b) := by
  classical
  rw [readCoefficients, ← Category.assoc]
  change ((Spec.preimage ((classifyingPoint a b h ≫ prod.snd) ≫ UniversalTate.yOneι 25)).hom curveULift.a₁,
    (Spec.preimage ((classifyingPoint a b h ≫ prod.snd) ≫ UniversalTate.yOneι 25)).hom curveULift.a₃) = _
  rw [classifyingPoint, prod.lift_snd, ← UniversalTate.coe_yOnePointsEquiv_apply, Equiv.apply_symm_apply]

private theorem algebraic_readCoefficients_of_closed (f : Spec (.of PlaneField) ⟶ X)
    (hc : IsClosed ({f (IsLocalRing.closedPoint PlaneField)} : Set X)) :
    IsAlgebraic ℚ (readCoefficients f).1 ∧ IsAlgebraic ℚ (readCoefficients f).2 := by
  let x := f (IsLocalRing.closedPoint PlaneField)
  let K := X.residueField x
  let π := rationalStructureMap 25
  have hs := smoothDimension_rationalYOne 25 (by decide)
  let : Smooth π := SmoothOfRelativeDimension.smooth 1 _
  have hΓ : IsClosedImmersion (X.fromSpecResidueField x) := isClosed_singleton_iff_isClosedImmersion.mp hc
  let R := Spec.preimage (X.fromSpecResidueField x ≫ π)
  have hfinite : IsFinite (X.fromSpecResidueField x ≫ π) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have hfin : R.hom.Finite := (IsFinite.SpecMap_iff R).mp (Spec.map_preimage _ ▸ hfinite)
  let : Algebra ℚ K := R.hom.toAlgebra
  have : Module.Finite ℚ K := hfin
  let ψ := X.descResidueField (Scheme.stalkClosedPointTo f)
  have hfac : Spec.map ψ ≫ X.fromSpecResidueField x = f := by
    rw [Scheme.fromSpecResidueField, ← Spec.map_comp_assoc, Scheme.residue_descResidueField,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  let j : K →ₐ[ℚ] PlaneField :=
    { toRingHom := ψ.hom
      commutes' c := RingHom.congr_fun
        (RingHom.ext_rat (ψ.hom.comp (algebraMap ℚ K)) (algebraMap ℚ PlaneField)) c }
  rw [← hfac, readCoefficients_comp]
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  exact ⟨(Algebra.IsAlgebraic.isAlgebraic _).algHom j, (Algebra.IsAlgebraic.isAlgebraic _).algHom j⟩

private theorem hits_generic (a b : PlaneField)
    (h : (a,b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder PlaneField 25)
    (htrans : ¬ (IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b)) :
    (classifyingPoint a b h ≫ i) (IsLocalRing.closedPoint PlaneField) = genericPoint C := by
  have hs := smoothDimension_rationalYOne 25 (by decide)
  have hdim : topologicalKrullDim X = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (rationalStructureMap 25)
  have hgen : classifyingPoint a b h (IsLocalRing.closedPoint PlaneField) = genericPoint X := by
    by_contra hn
    have hc := Scheme.isClosed_singleton_of_ne_genericPoint hdim.le hn
    have he := algebraic_readCoefficients_of_closed _ hc
    rw [readCoefficients_point] at he
    exact htrans he
  change i (classifyingPoint a b h (IsLocalRing.closedPoint PlaneField)) = genericPoint C
  rw [hgen, i.genericPoint_eq_of_isDominant]


/-- The two Tate coefficients commute with arbitrary embeddings of the field of a point. -/
theorem tateCoefficients_precomp {K L : Type} [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] (ψ : K →+* L) (f : Spec (.of K) ⟶ rationalYOne 25) :
    (UniversalTate.yOnePointsEquiv L 25 ((Spec.map (CommRingCat.ofHom ψ) ≫ f) ≫ prod.snd)).val =
      (ψ (UniversalTate.yOnePointsEquiv K 25 (f ≫ prod.snd)).val.1,
       ψ (UniversalTate.yOnePointsEquiv K 25 (f ≫ prod.snd)).val.2) := by
  simp [UniversalTate.coe_yOnePointsEquiv_apply, Category.assoc]

/-- A nonconstant exact-order marking over the plane field gives a field embedding compatible
with the generic scheme point of the normalized modular curve. -/
theorem exists_generic_marking_embedding (a b : PlaneField)
    (h : (a,b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder PlaneField 25)
    (htrans : ¬ (IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b)) :
    ∃ (f : Spec (.of PlaneField) ⟶ rationalYOne 25) (φ : C.functionField →ₐ[ℚ] PlaneField),
      f ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap ℚ PlaneField)) ∧
      (UniversalTate.yOnePointsEquiv PlaneField 25 (f ≫ prod.snd)).val = (a,b) ∧
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.fromSpecStalk (genericPoint C) = f ≫ i := by
  classical
  let f := classifyingPoint a b h
  let z := f ≫ i
  have hz : z (IsLocalRing.closedPoint PlaneField) = genericPoint C := hits_generic a b h htrans
  let e := C.presheaf.stalkCongr (Inseparable.of_eq hz)
  let φ₀ : C.functionField →+* PlaneField := (e.inv ≫ Scheme.stalkClosedPointTo z).hom
  let φ : C.functionField →ₐ[ℚ] PlaneField :=
    { toRingHom := φ₀
      commutes' c := RingHom.congr_fun
        (RingHom.ext_rat (φ₀.comp (algebraMap ℚ C.functionField)) (algebraMap ℚ PlaneField)) c }
  refine ⟨f,φ,?_,?_,?_⟩
  · exact prod.lift_fst _ _
  · simpa only [f, UniversalTate.coe_yOnePointsEquiv_apply, readCoefficients, Category.assoc] using
      readCoefficients_point a b h
  · change Spec.map (e.inv ≫ Scheme.stalkClosedPointTo z) ≫ C.fromSpecStalk (genericPoint C) = z
    have he : Spec.map e.inv ≫ C.fromSpecStalk (genericPoint C) =
        C.fromSpecStalk (z (IsLocalRing.closedPoint PlaneField)) :=
      C.SpecMap_stalkSpecializes_fromSpecStalk (Inseparable.of_eq hz).le
    rw [Spec.map_comp_assoc, he, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

/-- The arithmetic level-25 modular function field inherits the degree-five upper bound
from any generically classifying marked family on the plane model. -/
theorem gonality_curve25_le_of_marking (a b : PlaneField)
    (h : (a,b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder PlaneField 25)
    (htrans : ¬ (IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b)) :
    gonality ℚ (SectionFive.curve 25 (by decide)).functionField ≤ 5 := by
  let z := classifyingPoint a b h ≫ i
  have hz : z (IsLocalRing.closedPoint PlaneField) = genericPoint C := hits_generic a b h htrans
  let φ₀ : C.functionField →+* PlaneField :=
    ((C.presheaf.stalkCongr (by rw [hz]; exact Inseparable.rfl)).inv ≫ Scheme.stalkClosedPointTo z).hom
  let φ : C.functionField →ₐ[ℚ] PlaneField :=
    { toRingHom := φ₀
      commutes' c := RingHom.congr_fun
        (RingHom.ext_rat (φ₀.comp (algebraMap ℚ C.functionField)) (algebraMap ℚ PlaneField)) c }
  let E := φ.fieldRange
  let : Algebra ℚ E := E.algebra'
  let : Algebra E PlaneField := E.toAlgebra
  let := E.isScalarTower_mid'
  have hC : IsFunctionField ℚ C.functionField :=
    (isFunctionField_functionField_iff ℚ).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℚ)
  have hE : IsFunctionField ℚ E := gonality_pos_iff.mp (by
    rw [← φ.equivFieldRange.gonality_eq]
    exact gonality_pos_iff.mpr hC)
  have hP : IsFunctionField ℚ PlaneField := by
    let : FiniteDimensional (RatFunc ℚ) PlaneField := Module.finite_of_finrank_pos (by
      rw [planeField_degree]; decide)
    exact isFunctionField_iff_functionField.mpr inferInstance
  let : Algebra.IsAlgebraic E PlaneField := hE.isAlgebraic_of_isFunctionField hP
  let : Algebra.EssFiniteType ℚ PlaneField := hP.essFiniteType
  let : Algebra.EssFiniteType E PlaneField := Algebra.EssFiniteType.of_comp ℚ _ _
  let : FiniteDimensional E PlaneField := Algebra.finite_of_essFiniteType_of_isAlgebraic
  rw [φ.equivFieldRange.gonality_eq]
  exact (gonality_le_gonality_of_finiteDimensional (k := ℚ) (F := E)
    (F' := PlaneField)).trans planeField_gonality_le

#print axioms gonality_curve25_le_of_marking

end
end Remark35Rational
