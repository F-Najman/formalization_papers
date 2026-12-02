import SectionFiveGoodPrimeModel
import Remark44RationalPoint
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.RationalPoint.Degree
import TauCeti.AlgebraicGeometry.RationalPoint.Frobenius

/-! # The good model at two in Remark 4.4 -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti.AlgebraicGeometry WeierstrassCurve

namespace Remark44

noncomputable section

universe u

/-- The projective model of the mapped equation represents the base-changed scheme. -/
def projModelFibreIso {R K : Type u} [CommRing R] [CommRing K] (W : WeierstrassCurve R)
    (a : R →+* K) :
    pullback (Spec.map (CommRingCat.ofHom a)) W.projModelOver ≅ (W.map a).projModel :=
  (W.isPullback_projModelBaseChange a).flip.isoPullback.symm

@[reassoc (attr := simp)]
theorem projModelFibreIso_hom_comp {R K : Type u} [CommRing R] [CommRing K]
    (W : WeierstrassCurve R) (a : R →+* K) :
    (projModelFibreIso W a).hom ≫ (W.map a).projModelOver = pullback.fst _ _ :=
  (W.isPullback_projModelBaseChange a).flip.isoPullback_inv_fst

/-- Field-valued points of a projective Weierstrass model are the points of the mapped equation. -/
def projModelPointsOverEquiv {R K : Type u} [CommRing R] [Field K] (W : WeierstrassCurve R)
    [W.IsElliptic] (a : R →+* K) :
    {g : Spec (.of K) ⟶ W.projModel // g ≫ W.projModelOver = Spec.map (CommRingCat.ofHom a)} ≃
      (W.map a).toAffine.Point := by
  let h := W.isPullback_projModelBaseChange a
  refine Equiv.trans ?_ (W.map a).projModelPointsEquiv
  refine {
    toFun := fun g ↦ ⟨h.lift g.val (𝟙 _) (by simpa using g.property), h.lift_snd _ _ _⟩
    invFun := fun g ↦ ⟨g.val ≫ W.projModelBaseChange a, by
      rw [Category.assoc, projModelBaseChange_projModelOver, ← Category.assoc, g.property,
        Category.id_comp]⟩
    left_inv := fun g ↦ Subtype.ext (h.lift_fst _ _ _)
    right_inv := fun g ↦ Subtype.ext (h.hom_ext (h.lift_fst _ _ _) ((h.lift_snd _ _ _).trans g.property.symm)) }

/-- Field-valued points of a base-changed projective Weierstrass model are the points of the
coefficient equation over the field of values. -/
def projModelFibrePointsEquiv {R K L : Type u} [CommRing R] [CommRing K] [Field L] [Algebra K L]
    (W : WeierstrassCurve R) [W.IsElliptic] (a : R →+* K) :
    {g : Spec (.of L) ⟶ pullback (Spec.map (CommRingCat.ofHom a)) W.projModelOver //
      g ≫ pullback.fst _ _ = Spec.algebraMap K L} ≃
        ((W.map a).map (algebraMap K L)).toAffine.Point := by
  refine Equiv.trans (((Iso.refl _).homCongr (projModelFibreIso W a)).subtypeEquiv ?_)
    (projModelPointsOverEquiv (W.map a) (algebraMap K L))
  intro g
  change g ≫ pullback.fst _ _ = Spec.algebraMap K L ↔
    (𝟙 _ ≫ g ≫ (projModelFibreIso W a).hom) ≫ (W.map a).projModelOver = Spec.algebraMap K L
  simp

abbrev ModelDVR := SectionFive.GoodPrime.DVR 2
abbrev ModelResidue := ResidueField ModelDVR

instance modelEquation_isElliptic : (equation ModelDVR).IsElliptic := by
  let a := SectionFive.GoodPrime.reduction 2
  have hn : a (equation ModelDVR).Δ ≠ 0 := by
    rw [← map_Δ, equation_map]
    decide
  constructor
  apply (residue_ne_zero_iff_isUnit _).mp
  intro h
  have hm := (residue_eq_zero_iff _).mp h
  rw [← ker_eq_maximalIdeal a (SectionFive.GoodPrime.reduction_surjective 2)] at hm
  exact hn hm

abbrev goodModel : Scheme := (equation ModelDVR).projModel

abbrev goodModelStructure : goodModel ⟶ Spec (.of ModelDVR) :=
  (equation ModelDVR).projModelOver

/-- The equation gives a smooth proper relative curve with geometrically integral fibres. -/
theorem goodModel_good : SmoothOfRelativeDimension 1 goodModelStructure ∧
    IsProper goodModelStructure ∧ GeometricallyIntegral goodModelStructure :=
  ⟨inferInstance, inferInstance, inferInstance⟩

abbrev genericFibre : Scheme := pullback (Spec.algebraMap ModelDVR ℚ) goodModelStructure

abbrev genericFibreStructure : genericFibre ⟶ Spec (.of ℚ) := pullback.fst _ _

private theorem eqToIso_projModel_hom_comp {K : Type u} [CommRing K]
    {W W' : WeierstrassCurve K} (h : W = W') :
    (eqToIso (congrArg projModel h)).hom ≫ W'.projModelOver = W.projModelOver := by
  subst W'
  simp

/-- The generic fibre is the projective curve of the given rational equation. -/
def genericFibreIso : genericFibre ≅ (equation ℚ).projModel :=
  projModelFibreIso (equation ModelDVR) (algebraMap ModelDVR ℚ) ≪≫
    eqToIso (congrArg projModel (equation_map (algebraMap ModelDVR ℚ)))

@[reassoc (attr := simp)]
theorem genericFibreIso_hom_comp :
    genericFibreIso.hom ≫ (equation ℚ).projModelOver = genericFibreStructure := by
  unfold genericFibreIso
  rw [Iso.trans_hom, Category.assoc,
    eqToIso_projModel_hom_comp (equation_map (algebraMap ModelDVR ℚ)),
    projModelFibreIso_hom_comp]

abbrev specialFibre : Scheme := pullback (Spec.algebraMap ModelDVR ModelResidue) goodModelStructure

abbrev specialFibreStructure : specialFibre ⟶ Spec (.of ModelResidue) := pullback.fst _ _

abbrev Four := GaloisField 2 2

/-- The quadratic extension of the residue field, using its identification with `ZMod 2`. -/
instance fourAlgebra : Algebra ModelResidue Four :=
  ((algebraMap (ZMod 2) Four).comp (SectionFive.GoodPrime.residueFieldIso 2).toRingHom).toAlgebra

/-- The points of the special fibre over the quadratic extension are the points of the
reduced equation over that field. -/
def specialFibrePointsEquiv :
    {g : Spec (.of Four) ⟶ specialFibre // g ≫ specialFibreStructure =
      Spec.algebraMap ModelResidue Four} ≃ (equation Four).toAffine.Point := by
  simpa only [equation_map] using
    (projModelFibrePointsEquiv (L := Four) (equation ModelDVR) (algebraMap ModelDVR ModelResidue))

/-- The scheme point count of the actual special fibre is the equation-level count. -/
theorem specialFibre_numberOfRationalPoints :
    specialFibreStructure.numberOfRationalPoints Four = Nat.card (equation Four).toAffine.Point :=
  Nat.card_congr specialFibrePointsEquiv

/-- The scheme point count at the quadratic extension of the residue field. -/
theorem specialFibre_pointCount_two :
    specialFibreStructure.pointCount 2 = Nat.card (equation Four).toAffine.Point := by
  let e := SectionFive.GoodPrime.residueFieldIso 2
  let : Finite ModelResidue := Finite.of_injective _ e.injective
  have hk : Nat.card ModelResidue = 2 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
  have hL : Nat.card Four = 4 := GaloisField.card 2 2 (by decide)
  have hdim : Module.finrank ModelResidue Four = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ModelResidue) (V := Four)
    rw [hk, hL] at h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (h.symm.trans (by decide))
  have h := specialFibreStructure.pointCount_eq_numberOfRationalPoints Four
  rwa [hdim, specialFibre_numberOfRationalPoints] at h

#print axioms projModelFibrePointsEquiv
#print axioms goodModel_good
#print axioms genericFibreIso_hom_comp
#print axioms specialFibre_numberOfRationalPoints
#print axioms specialFibre_pointCount_two

end
end Remark44
