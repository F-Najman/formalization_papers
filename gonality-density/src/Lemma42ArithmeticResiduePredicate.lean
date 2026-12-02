import Lemma42ResidueTransport

/-! # The common field-level conclusion for a marked residue comparison -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

private theorem range_subset_of_abel_factorization {S : Scheme.{u}} {A H J : Over S}
    {ab : H ⟶ J} {a : A ⟶ J} (h : ∃ w, w ≫ ab = a) :
    Set.range a.left ⊆ Set.range ab.left := by
  obtain ⟨w, hw⟩ := h
  rintro _ ⟨z, rfl⟩
  exact ⟨w.left z, congrArg (fun m ↦ m.left z) hw⟩

section Curve

variable {k k' : Type u} [Field k] [Field k'] {C : Scheme.{u}}
  (p : C ⟶ Spec (.of k')) [IsProper p] [SmoothOfRelativeDimension 1 p]
  [RelativeDimensionLE 1 p] [GeometricallyConnected p] [HasPicardScheme p]
  (t : Spec (.of k) ⟶ Spec (.of k'))

local instance proper_curve_for_transported_residue : IsProper (Over.mk (pullback.fst t p)).hom :=
  inferInstanceAs (IsProper (pullback.fst t p))

local instance dimension_curve_for_transported_residue : RelativeDimensionLE 1 (Over.mk (pullback.fst t p)).hom :=
  inferInstanceAs (RelativeDimensionLE 1 (pullback.fst t p))

local instance picard_curve_for_transported_residue : HasPicardScheme (Over.mk (pullback.fst t p)).hom :=
  (picardSchemeBaseChangeRepresentableBy p t).isRepresentable

variable {X : Over (Spec (.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [RelativeDimensionLE 1 X.hom] [GeometricallyIntegral X.hom] [HasPicardScheme X.hom]
  (e : X ≅ Over.mk (pullback.fst t p))
  [HasPicardComponent p 0] [HasPicardComponent X.hom 0]
  {d : ℕ} [HasPicardComponent p (d : ℤ)] [HasPicardComponent X.hom (d : ℤ)]
  {H₀ : Over (Spec (.of k))}
  (r₀ : (relativeEffectiveCartierDegreeSubfunctor X.hom d).toFunctor.RepresentableBy H₀)

set_option backward.isDefEq.respectTransparency false in
/-- The transported homomorphism, translated point, finite kernel, and effective divisor
family, together with the equalities identifying all of them on the new curve. -/
def TransportedResidueReduction {B : Grp (Over (Spec (.of k')))}
    (i : B ⟶ Grp.mk (picardComponent p 0))
    (x : 𝟙_ (Over (Spec (.of k'))) ⟶ picardComponent p (d : ℤ)) : Prop :=
    ∃ (i₀ : (Over.pullback t).mapGrp.obj B ⟶ Grp.mk (picardComponent X.hom 0))
      (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ picardComponent X.hom (d : ℤ)),
      IsFinite (kernel i₀).X.hom ∧
      i₀.hom.hom ≫ picardComponentι X.hom 0 =
        transportPicardMorphism p t e (i.hom.hom ≫ picardComponentι p 0) ∧
      x₀ ≫ picardComponentι X.hom (d : ℤ) = fibreSection t (x ≫ picardComponentι p (d : ℤ)) ≫
        (picardSchemeBaseChangeIso p t).inv ≫ (picardSchemeSourceIso e).hom ∧
      transportPicardMorphism p t e (translatedJacobianMap p i x) = translatedJacobianMap X.hom i₀ x₀ ∧
      (∃ w, w ≫ effectiveDivisorAbelMorphism X.hom r₀ = translatedJacobianMap X.hom i₀ x₀) ∧
      Set.range (translatedJacobianMap X.hom i₀ x₀).left ⊆
        Set.range (effectiveDivisorAbelMorphism X.hom r₀).left ∧
      HasDivisorFamily X.hom d (translatedJacobianMap X.hom i₀ x₀)

variable [IsClosedImmersion (picardComponentι p 0).left] [IsOpenImmersion (picardComponentι p 0).left]
  [IsClosedImmersion (picardComponentι X.hom 0).left] [IsOpenImmersion (picardComponentι X.hom 0).left]
  [GeometricallyConnected (picardComponent p 0).hom] [ConnectedSpace (picardComponent X.hom 0).left]
  {H : Over (Spec (.of k'))} (r : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H)

set_option backward.isDefEq.respectTransparency false in
/-- An Abel factorization on the initial curve provides the marked specialization on the
transported curve. -/
theorem transportedResidueReduction_of_marked [IsClosedImmersion (effectiveDivisorAbelMorphism p r).left]
    {B : Grp (Over (Spec (.of k')))} (i : B ⟶ Grp.mk (picardComponent p 0))
    (x : 𝟙_ (Over (Spec (.of k'))) ⟶ picardComponent p (d : ℤ))
    (hi : IsFinite (kernel i).X.hom)
    (hfactor : ∃ w : B.X ⟶ H, w ≫ effectiveDivisorAbelMorphism p r = translatedJacobianMap p i x) :
    TransportedResidueReduction p t e r₀ i x := by
  obtain ⟨i₀, x₀, hKi, hi₀, hx₀, hTrans, hfactor₀, hFam₀⟩ :=
    transport_special_marked_translate p t e (d := d) (H := H) (H₀ := H₀) r r₀ (B := B) i x hi hfactor
  exact ⟨i₀, x₀, hKi, hi₀, hx₀, hTrans, hfactor₀, range_subset_of_abel_factorization hfactor₀, hFam₀⟩

end Curve

end
end Lemma42

#print axioms Lemma42.transportedResidueReduction_of_marked
