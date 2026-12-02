import DensityPicardClasses
import DensityAbelFamily
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.CartierDivisor.WeilComparison
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-! # The effective Abel point of a closed point on a smooth curve -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.IdealSheafData
open MonoidalCategory CartesianMonoidalCategory

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [C.IsCurveOver k] [Smooth (C ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "f" => C ↘ Spec (CommRingCat.of k)
local notation "T" => Over.mk (𝟙 S)

include k in
omit [Smooth (C ↘ Spec (.of k))] in
private theorem curveNoetherian : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C

private theorem curveDVR (x : CodimensionOnePoint C) :
    IsDiscreteValuationRing (C.presheaf.stalk (x : C)) := isDiscreteValuationRing_stalk_of_smooth k x

include k in
omit [Smooth (C ↘ Spec (.of k))] in
set_option backward.isDefEq.respectTransparency false in
private theorem closedPoint_codimOne {x : C} (hx : IsClosed ({x} : Set C)) :
    Order.coheight x = 1 := by
  rw [TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k).le]
  intro h
  rw [h] at hx
  obtain ⟨a, b, hab⟩ := @exists_pair_ne C (Scheme.IsCurveOver.nontrivial k C)
  have hall (y : C) : y = genericPoint C :=
    (genericPoint_specializes y).mem_closed hx rfl
  exact hab ((hall a).trans (hall b).symm)

include k in
private theorem curveUFD (x : C) : UniqueFactorizationMonoid (C.presheaf.stalk x) := by
  by_cases h : x = genericPoint C
  · subst x
    exact inferInstanceAs (UniqueFactorizationMonoid C.functionField)
  · have h' : Order.coheight x = 1 :=
      (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k).le).mpr h
    have : IsDiscreteValuationRing (C.presheaf.stalk x) :=
      curveDVR (k := k) (⟨x, h'⟩ : CodimensionOnePoint C)
    infer_instance

variable {d : ℕ} (x : ClosedPointsOfDegree (k := k) (X := C) d)

local notation "p" => C.fromSpecResidueField x.val

private instance pointClosedImmersion : IsClosedImmersion p :=
  isClosed_singleton_iff_isClosedImmersion.mp x.property.1

omit [C.IsCurveOver k] [Smooth (C ↘ Spec (.of k))] in
private theorem ker_eq_vanishing_closedPoint :
    (p).ker = vanishingIdeal ⟨closure {x.val}, isClosed_closure⟩ := by
  have hSupp : (p).ker.support = ⟨closure {x.val}, isClosed_closure⟩ := by
    ext
    simp [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField]
  have hRed : IsReduced (p).ker.subscheme := isReduced_of_isOpenImmersion (inv (p).toImage)
  rw [← hSupp, vanishingIdeal_support]
  exact ((isReduced_subscheme_iff_radical_eq (p).ker).mp hRed).symm

private theorem isRelativeEffectiveCartier_closedPoint :
    (p).ker.IsRelativeEffectiveCartier f := by
  have h : Flat ((p).ker.subschemeι ≫ f) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat) (p).toImage,
      ← Category.assoc, Scheme.Hom.toImage_imageι]
    rw [Scheme.fromSpecResidueField_comp_over]
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  refine ⟨?_, h⟩
  rw [ker_eq_vanishing_closedPoint]
  let : IsNoetherian C := curveNoetherian (k := k)
  let (z : C) := curveUFD (k := k) z
  exact isEffectiveCartier_vanishingIdeal_closure_singleton (closedPoint_codimOne (k := k) x.property.1)

private instance finite_closedPoint_over : IsFinite ((p).ker.subschemeι ≫ f) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite) (p).toImage,
    ← Category.assoc, Scheme.Hom.toImage_imageι]
  exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance

private instance flat_closedPoint_over : Flat ((p).ker.subschemeι ≫ f) :=
  (isRelativeEffectiveCartier_closedPoint x).flat

private theorem finrank_closedPoint_over (z : S) :
    ((p).ker.subschemeι ≫ f).finrank z = d := by
  have hFinite : IsFinite (p ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have hComp := Scheme.fromSpecResidueField_comp_over (k := k) (X := C) x.val
  change p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (C.residueField x.val))) at hComp
  have hFinite' : IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap k (C.residueField x.val)))) := hComp ▸ hFinite
  have : Module.Finite k (C.residueField x.val) :=
    (RingHom.finite_algebraMap).mp ((IsFinite.SpecMap_iff _).mp hFinite')
  calc
    ((p).ker.subschemeι ≫ f).finrank z = ((p).toImage ≫ ((p).ker.subschemeι ≫ f)).finrank z :=
      (congrFun (Scheme.Hom.finrank_comp_left_of_isIso (p).toImage ((p).ker.subschemeι ≫ f)) z).symm
    _ = (p ≫ f).finrank z := by rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    _ = Module.finrank k (C.residueField x.val) := by
      rw [hComp]
      exact (Scheme.Hom.finrank_SpecMap_algebraMap k (C.residueField x.val) z).trans
        (congrFun (Module.rankAtStalk_eq_finrank_of_free
          (R := k) (M := C.residueField x.val)) z)
    _ = d := ((f).residueDegree_eq_finrank x.val).symm.trans x.property.2

local notation "q" => pullback.snd (𝟙 S) f

/-- The reduced closed point is a relative effective Cartier divisor over the base field,
with rank equal to its residue degree. -/
def closedPointEffectiveDivisor [RelativeDimensionLE 1 f] :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T) :=
  let hPb := (IsPullback.of_hasPullback (𝟙 S) f).flip
  let hRel := (isRelativeEffectiveCartier_closedPoint x).comap_of_isPullback hPb
  ⟨⟨(p).ker.comap q, (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mpr hRel⟩,
    (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mpr (funext fun z ↦
      ((p).ker.finrank_comap_of_isPullback f q (pullback.fst (𝟙 S) f) (𝟙 S) hPb z).trans
        (finrank_closedPoint_over x ((𝟙 S) z)))⟩

private def closedPointWeilLineClass : LineBundleClass C :=
  letI : IsNoetherian C := curveNoetherian (k := k)
  letI (z : CodimensionOnePoint C) := curveDVR (k := k) z
  SchemeWeilDivisor.toLineBundleClass (Scheme.IsCurveOver.coheight_le_one (k := k))
    (closedPointDivisor x)

private theorem closedPointIdealClass :
    (LineBundleClass.mk (isRelativeEffectiveCartier_closedPoint x).isEffectiveCartier.toInvertibleSheaf)⁻¹ =
      closedPointWeilLineClass x := by
  let : IsNoetherian C := curveNoetherian (k := k)
  let (z : CodimensionOnePoint C) := curveDVR (k := k) z
  let (z : C) := curveUFD (k := k) z
  unfold closedPointWeilLineClass
  have hI := ker_eq_vanishing_closedPoint x
  let z : CodimensionOnePoint C := ⟨x.val, closedPoint_codimOne (k := k) x.property.1⟩
  let hCart := isEffectiveCartier_vanishingIdeal_closure_singleton z.property
  have hClasses :
      (LineBundleClass.mk (isRelativeEffectiveCartier_closedPoint x).isEffectiveCartier.toInvertibleSheaf)⁻¹ =
        (LineBundleClass.mk hCart.toInvertibleSheaf)⁻¹ := by
    congr 1
    generalize (isRelativeEffectiveCartier_closedPoint x).isEffectiveCartier = h
    revert h
    rw [hI]
    intro h
    rfl
  rw [hClasses, ← Scheme.IdealSheafData.IsEffectiveCartier.toLineBundleClass_toCartierDivisor,
    Scheme.CartierDivisor.toLineBundleClass_eq_toWeilDivisor,
    toWeilDivisor_toCartierDivisor_vanishingIdeal_closure_singleton]
  rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Cartier divisor of the reduced point gives its original Weil-divisor Picard class. -/
theorem effectiveDivisorPicardClass_closedPointEffectiveDivisor [RelativeDimensionLE 1 f] :
    effectiveDivisorPicardClass f (closedPointEffectiveDivisor x) = closedPointPicardClass x := by
  let h := (isRelativeEffectiveCartier_closedPoint x).isEffectiveCartier
  let h' := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp (closedPointEffectiveDivisor x).val.property).isEffectiveCartier
  have hL := Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf h h'
  rw [effectiveDivisorPicardClass, closedPointPicardClass, picardSheafPoints.ofLineBundleClass_apply]
  change (relativePicardToFppfSheaf f).app (op T)
    (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk h'.toInvertibleSheaf)⁻¹) = _
  rw [← hL, ← LineBundleClass.pullback_inv, closedPointIdealClass x]
  simp only [closedPointWeilLineClass, toMul_ofMul]

set_option backward.isDefEq.respectTransparency false in
/-- The class section of a closed point lifts to the actual represented Abel map over the field. -/
theorem exists_effectiveAbelPoint_of_closedPoint [RelativeDimensionLE 1 f]
    [HasPicardScheme f] {H : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    ∃ a : T ⟶ H, a ≫ effectiveDivisorAbelMorphism f r = closedPointPicardSection x := by
  let a := r.homEquiv.symm (closedPointEffectiveDivisor x)
  refine ⟨a, (picardSchemeRepresentableBy f).homEquiv.injective ?_⟩
  rw [homEquiv_comp_effectiveDivisorAbelMorphism]
  change effectiveDivisorPicardClass f (r.homEquiv (r.homEquiv.symm (closedPointEffectiveDivisor x))) =
    (picardSchemeRepresentableBy f).homEquiv ((picardSchemeRepresentableBy f).homEquiv.symm (closedPointPicardClass x))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, effectiveDivisorPicardClass_closedPointEffectiveDivisor x]

#print axioms closedPointEffectiveDivisor
#print axioms effectiveDivisorPicardClass_closedPointEffectiveDivisor
#print axioms exists_effectiveAbelPoint_of_closedPoint

end
end GonalityDensity
