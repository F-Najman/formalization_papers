import GonalityDVRConcreteFibres
import Lemma42AbelGeometric
import Theorem11Arithmetic
import Theorem11GoodReduction
import SectionFiveGoodPrimeModel

/-! # The gonality specializations used in Section 2 of Paper 63 -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalitySpecialization
open IsLocalRing

namespace Paper63

noncomputable section

section Rational

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]

/-- At good reduction over a DVR, the gonality over the residue field is at most
the gonality over the fraction field. Both fibres use their own ground fields. -/
theorem residueGonality_le_fractionGonality (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    fieldMorphismGonality (pullback.fst (Spec.algebraMap R (ResidueField R)) f) ≤
      fieldMorphismGonality (pullback.fst (Spec.algebraMap R K) f) := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of R)) := inferInstanceAs (IsProper f)
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of R)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 f)
  have : GeometricallyIntegral (X ↘ Spec (.of R)) := inferInstanceAs (GeometricallyIntegral f)
  have : IsRegularLocalRing R := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mpr (by
    rw [finrank_CotangentSpace_eq_one, IsDiscreteValuationRing.ringKrullDim_eq_one]
    norm_num)
  have : IsRegularRing R := inferInstance
  obtain ⟨j, hfin, hover⟩ := Theorem11.exists_finite_pencil_goodModel (R := R) (X := X)
  let s := Spec.algebraMap R (ResidueField R)
  let g := Spec.algebraMap R K
  rw [fieldMorphismGonality_eq_of_isoOver (pullbackSymmetry s f)
    (pullbackSymmetry_hom_comp_snd s f),
    fieldMorphismGonality_eq_of_isoOver (pullbackSymmetry g f)
      (pullbackSymmetry_hom_comp_snd g f)]
  exact gonality_le_of_finiteToProjectiveLine_dvr_concrete K j

end Rational

section Geometric

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme} (f : X ⟶ Spec (.of R))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- An algebraically closed coefficient field computes the geometric gonality
of the intermediate field fibre after the composed base change. -/
theorem geometricGonality_fibre_eq
    {k L : Type} [Field k] [Field L] [IsAlgClosed L]
    (s : Spec (.of k) ⟶ Spec (.of R)) (t : Spec (.of L) ⟶ Spec (.of k)) :
    fieldMorphismGonality (pullback.fst (t ≫ s) f) =
      Lemma42.geometricGonality (pullback.fst s f) := by
  rw [← fieldMorphismGonality_eq_of_isoOver (pullbackRightPullbackFstIso s f t)
    (pullbackRightPullbackFstIso_hom_fst s f t)]
  exact Lemma42.fieldMorphismGonality_eq_geometricGonality (pullback.fst s f) t

/-- The geometric residue gonality is a lower bound on every field-valued fibre
of a smooth proper geometrically integral relative curve over a DVR. -/
theorem geometricResidueGonality_le_fieldFibreGonality
    {K : Type} [Field K] (g : Spec (.of K) ⟶ Spec (.of R)) :
    Lemma42.geometricGonality (pullback.fst (Spec.algebraMap R (ResidueField R)) f) ≤
      fieldMorphismGonality (pullback.fst g f) := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of R)) := inferInstanceAs (IsProper f)
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of R)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 f)
  have : GeometricallyIntegral (X ↘ Spec (.of R)) := inferInstanceAs (GeometricallyIntegral f)
  obtain ⟨j, hfin, hover⟩ := Theorem11.exists_finite_pencil_goodModel (R := R) (X := X)
  rw [← geometricGonality_fibre_eq f (Spec.algebraMap R (ResidueField R))
    (Spec.algebraMap (ResidueField R) (AlgebraicClosure (ResidueField R)))]
  by_contra! h
  exact (lt_irrefl _) (Theorem11.degree_lt_gonality_of_geometricSpecial f j hover.comp_over _ h g)

/-- Geometric gonality cannot increase on passing from the generic to the special
fibre of a good model over a discrete valuation ring. -/
theorem geometricResidueGonality_le_geometricFractionGonality
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] :
    Lemma42.geometricGonality (pullback.fst (Spec.algebraMap R (ResidueField R)) f) ≤
      Lemma42.geometricGonality (pullback.fst (Spec.algebraMap R K) f) := by
  rw [← geometricGonality_fibre_eq f (Spec.algebraMap R K) (Spec.algebraMap K (AlgebraicClosure K))]
  exact geometricResidueGonality_le_fieldFibreGonality f _

end Geometric

open SectionFive.GoodPrime

set_option backward.isDefEq.respectTransparency false in
/-- Equation (2.1) of version 1 for an arbitrary curve over ℚ with a good model at
the rational prime `p`. The two geometric gonalities use `ℚ̄` and `F̄ₚ`. -/
theorem paper63_equation21 (p : ℕ) [Fact p.Prime] {X : Scheme}
    (f : X ⟶ Spec (.of (DVR p)))
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] :
    Lemma42.geometricGonality
        (pullback.fst (Spec.map (CommRingCat.ofHom (reduction p))) f) ≤
      Lemma42.geometricGonality (pullback.fst (Spec.algebraMap (DVR p) ℚ) f) := by
  let R := DVR p
  let s := Spec.algebraMap R (ResidueField R)
  let r := Spec.map (CommRingCat.ofHom (reduction p))
  let t := Spec.map (CommRingCat.ofHom (residueFieldIso p).toRingHom)
  have ht : t ≫ s = r := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (residueFieldIso p) (Ideal.Quotient.mk _ x) = reduction p x
    rfl
  let w := Spec.algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hspec : Lemma42.geometricGonality (pullback.fst r f) =
      Lemma42.geometricGonality (pullback.fst s f) := by
    rw [← geometricGonality_fibre_eq f r w, ← ht, ← Category.assoc]
    exact geometricGonality_fibre_eq f s (w ≫ t)
  rw [hspec]
  exact geometricResidueGonality_le_geometricFractionGonality f ℚ

end
end Paper63

#print axioms Paper63.residueGonality_le_fractionGonality
#print axioms Paper63.geometricResidueGonality_le_geometricFractionGonality
#print axioms Paper63.paper63_equation21
