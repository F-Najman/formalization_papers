import Lemma42ResidueTransportJacobian
import Lemma42AbelHenselization

/-! # The translated divisor family over the original residue field -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open scoped Obj

namespace Lemma42

noncomputable section

universe u

/-- Translation of a homomorphism to the intrinsic Jacobian by a given degree class. -/
abbrev translatedJacobianMap {S C : Scheme.{u}} (p : C ⟶ S)
    [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyConnected p] [HasPicardScheme p] [HasPicardComponent p 0] {d : ℤ} [HasPicardComponent p d]
    {B : Grp (Over S)} (i : B ⟶ Grp.mk (picardComponent p 0))
    (x : 𝟙_ (Over S) ⟶ picardComponent p d) : B.X ⟶ picardScheme p :=
  (i.hom.hom ≫ picardComponentι p 0) ≫ (leftTranslation (x ≫ picardComponentι p d)).hom

private theorem degreeAbelMorphism_comp_picardComponentι {S C : Scheme.{u}} (p : C ⟶ S)
    [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]
    [HasPicardScheme p] {d : ℕ} [HasPicardComponent p (d : ℤ)] {H : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H) :
    effectiveDivisorComponentAbelMorphism p r (picardComponentRepresentableBy p (d : ℤ)) ≫
      picardComponentι p (d : ℤ) = effectiveDivisorAbelMorphism p r := by
  apply (picardSchemeRepresentableBy p).homEquiv.injective
  rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
  have h₁ := homEquiv_comp_effectiveDivisorComponentAbelMorphism p r
    (picardComponentRepresentableBy p (d : ℤ)) (𝟙 H)
  have h₂ := homEquiv_comp_effectiveDivisorAbelMorphism p r (𝟙 H)
  simpa only [Category.id_comp] using h₁.trans h₂.symm

section Curve

variable {k k' : Type u} [Field k] [Field k'] {C : Scheme.{u}}
  (p : C ⟶ Spec (.of k')) [IsProper p] [SmoothOfRelativeDimension 1 p]
  [RelativeDimensionLE 1 p] [GeometricallyConnected p] [HasPicardScheme p]
  (t : Spec (.of k) ⟶ Spec (.of k'))

local instance proper_curve_for_residue_marking : IsProper (Over.mk (pullback.fst t p)).hom :=
  inferInstanceAs (IsProper (pullback.fst t p))

local instance dimension_curve_for_residue_marking : RelativeDimensionLE 1 (Over.mk (pullback.fst t p)).hom :=
  inferInstanceAs (RelativeDimensionLE 1 (pullback.fst t p))

local instance picard_curve_for_residue_marking : HasPicardScheme (Over.mk (pullback.fst t p)).hom :=
  (picardSchemeBaseChangeRepresentableBy p t).isRepresentable

variable {X : Over (Spec (.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [RelativeDimensionLE 1 X.hom] [GeometricallyIntegral X.hom] [HasPicardScheme X.hom]
  (e : X ≅ Over.mk (pullback.fst t p))
  [HasPicardComponent p 0] [HasPicardComponent X.hom 0]
  [IsClosedImmersion (picardComponentι p 0).left] [IsOpenImmersion (picardComponentι p 0).left]
  [IsClosedImmersion (picardComponentι X.hom 0).left] [IsOpenImmersion (picardComponentι X.hom 0).left]
  [GeometricallyConnected (picardComponent p 0).hom] [ConnectedSpace (picardComponent X.hom 0).left]
  {d : ℕ} [HasPicardComponent p (d : ℤ)] [HasPicardComponent X.hom (d : ℤ)]
  {H : Over (Spec (.of k'))} {H₀ : Over (Spec (.of k))}
  (r : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H)
  (r₀ : (relativeEffectiveCartierDegreeSubfunctor X.hom d).toFunctor.RepresentableBy H₀)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 60000 in
/-- The special translate, finite kernel, and degree-`d` Cartier divisor family transport
to the original residue curve. The new point and homomorphism are characterized by their
comparison with the old ones in the full Picard scheme. -/
theorem transport_special_marked_translate [IsClosedImmersion (effectiveDivisorAbelMorphism p r).left]
    {B : Grp (Over (Spec (.of k')))} (i : B ⟶ Grp.mk (picardComponent p 0))
    (x : 𝟙_ (Over (Spec (.of k'))) ⟶ picardComponent p (d : ℤ))
    (hi : IsFinite (kernel i).X.hom)
    (hfactor : ∃ w : B.X ⟶ H, w ≫ effectiveDivisorAbelMorphism p r = translatedJacobianMap p i x) :
    ∃ (i₀ : (Over.pullback t).mapGrp.obj B ⟶ Grp.mk (picardComponent X.hom 0))
      (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ picardComponent X.hom (d : ℤ)),
      IsFinite (kernel i₀).X.hom ∧
      i₀.hom.hom ≫ picardComponentι X.hom 0 =
        transportPicardMorphism p t e (i.hom.hom ≫ picardComponentι p 0) ∧
      x₀ ≫ picardComponentι X.hom (d : ℤ) = fibreSection t (x ≫ picardComponentι p (d : ℤ)) ≫
        (picardSchemeBaseChangeIso p t).inv ≫ (picardSchemeSourceIso e).hom ∧
      transportPicardMorphism p t e (translatedJacobianMap p i x) = translatedJacobianMap X.hom i₀ x₀ ∧
      (∃ w₀ : ((Over.pullback t).mapGrp.obj B).X ⟶ H₀,
        w₀ ≫ effectiveDivisorAbelMorphism X.hom r₀ = translatedJacobianMap X.hom i₀ x₀) ∧
      HasDivisorFamily X.hom d (translatedJacobianMap X.hom i₀ x₀) := by
  obtain ⟨i₀, hKi, hι⟩ := exists_transport_jacobian_hom p t e i hi
  obtain ⟨w, hw⟩ := hfactor
  obtain ⟨⟨w₀, hw₀⟩, hFam⟩ := transport_abel_factorization_and_family p t e r r₀
    (translatedJacobianMap p i x) w hw
  let z := fibreSection t (x ≫ picardComponentι p (d : ℤ)) ≫
    (picardSchemeBaseChangeIso p t).inv ≫ (picardSchemeSourceIso e).hom
  let b₀ := transportPicardMorphism p t e (translatedJacobianMap p i x)
  have hb₀ : b₀ = (i₀.hom.hom ≫ picardComponentι X.hom 0) ≫ (leftTranslation z).hom := by
    change transportPicardMorphism p t e ((i.hom.hom ≫ picardComponentι p 0) ≫
      (leftTranslation (x ≫ picardComponentι p (d : ℤ))).hom) = _
    rw [transportPicardMorphism_translate, hι]
  let B₀ := (Over.pullback t).mapGrp.obj B
  have hVal : η[B₀.X] ≫ b₀ = z := by
    rw [hb₀, ← Category.assoc, ← Category.assoc, IsMonHom.one_hom,
      IsMonHom.one_hom, comp_leftTranslation_hom, MonObj.one_eq_one, _root_.mul_one]
    exact Category.id_comp z
  let βd := effectiveDivisorComponentAbelMorphism X.hom r₀
    (picardComponentRepresentableBy X.hom (d : ℤ))
  let x₀ := η[B₀.X] ≫ w₀ ≫ βd
  have hx₀ : x₀ ≫ picardComponentι X.hom (d : ℤ) = z := by
    change (η[B₀.X] ≫ w₀ ≫ βd) ≫ picardComponentι X.hom (d : ℤ) = z
    rw [Category.assoc, Category.assoc, degreeAbelMorphism_comp_picardComponentι, hw₀]
    exact hVal
  have hTrans : b₀ = translatedJacobianMap X.hom i₀ x₀ := by
    change b₀ = (i₀.hom.hom ≫ picardComponentι X.hom 0) ≫
      (leftTranslation (x₀ ≫ picardComponentι X.hom (d : ℤ))).hom
    rw [hx₀, hb₀]
  exact ⟨i₀, x₀, hKi, hι, hx₀, hTrans, ⟨w₀, hw₀.trans hTrans⟩, hTrans ▸ hFam⟩

end Curve

#print axioms transport_special_marked_translate

end
end Lemma42
