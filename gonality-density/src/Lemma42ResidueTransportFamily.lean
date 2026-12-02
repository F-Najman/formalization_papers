import Lemma42MarkedFamily
import Lemma42AbelContainment

/-! # Transporting the effective divisor family to the identified special curve -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

section Family

variable {k k' : Type u} [Field k] [Field k'] {C : Scheme.{u}}
  (p : C ⟶ Spec (.of k')) [IsProper p] [RelativeDimensionLE 1 p] [HasPicardScheme p]
  (t : Spec (.of k) ⟶ Spec (.of k'))

local instance proper_curve_to_transport : IsProper (Over.mk (pullback.fst t p)).hom :=
  inferInstanceAs (IsProper (pullback.fst t p))

local instance dimension_curve_to_transport : RelativeDimensionLE 1 (Over.mk (pullback.fst t p)).hom :=
  inferInstanceAs (RelativeDimensionLE 1 (pullback.fst t p))

local instance picard_curve_to_transport : HasPicardScheme (Over.mk (pullback.fst t p)).hom :=
  (picardSchemeBaseChangeRepresentableBy p t).isRepresentable

variable {X : Over (Spec (.of k))} [IsProper X.hom] [RelativeDimensionLE 1 X.hom]
  [HasPicardScheme X.hom] (e : X ≅ Over.mk (pullback.fst t p))

/-- The transported morphism sends the same scheme points, after scalar change, to their
classes on the canonically identified curve. -/
abbrev transportPicardMorphism {B : Over (Spec (.of k'))} (b : B ⟶ picardScheme p) :
    (Over.pullback t).obj B ⟶ picardScheme X.hom :=
  baseChangedPicardMorphism p t b ≫ (picardSchemeSourceIso e).hom

variable {d : ℕ} {H : Over (Spec (.of k'))} {H₀ : Over (Spec (.of k))}
  (r : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H)
  (r₀ : (relativeEffectiveCartierDegreeSubfunctor X.hom d).toFunctor.RepresentableBy H₀)

include t e in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- A closed Abel map stays a closed immersion on the identified curve's actual divisor
scheme after scalar change. -/
theorem isClosedImmersion_abel_of_transport [IsClosedImmersion (effectiveDivisorAbelMorphism p r).left] :
    IsClosedImmersion (effectiveDivisorAbelMorphism X.hom r₀).left := by
  let β := effectiveDivisorAbelMorphism p r
  let β' := baseChangedAbel p t r
  let β₀ := effectiveDivisorAbelMorphism X.hom r₀
  let P := picardSchemeBaseChangeIso p t
  let E := picardSchemeSourceIso e
  let D := degreeDivisorSchemeSourceIso e r₀ (relativeDivisorBaseChangeRepresentableBy p t r)
  have hβ : β' ≫ P.hom = (Over.pullback t).map β :=
    effectiveDivisorAbelMorphism_baseChange p t r
  have hβ' : IsClosedImmersion (β'.left ≫ P.hom.left) := by
    change IsClosedImmersion (β' ≫ P.hom).left
    rw [hβ]
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (Over.isPullback_pullback_map_left t β).flip inferInstance
  have : IsClosedImmersion β'.left :=
    (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ P.hom.left).mp hβ'
  have he : β' ≫ E.hom = D.hom ≫ β₀ := effectiveDivisorAbelMorphism_sourceIso e r₀
    (relativeDivisorBaseChangeRepresentableBy p t r)
  have h : IsClosedImmersion (D.hom.left ≫ β₀.left) := by
    change IsClosedImmersion (D.hom ≫ β₀).left
    rw [← he]
    exact inferInstanceAs (IsClosedImmersion (β'.left ≫ E.hom.left))
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) D.hom.left _).mp h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- Transport the actual factorization and its degree-`d` Cartier divisor family.
The resulting family is finite and flat with the same degree, and every test fibre
is the unique divisor in the transported class. -/
theorem transport_abel_factorization_and_family [IsClosedImmersion (effectiveDivisorAbelMorphism p r).left]
    {B : Over (Spec (.of k'))} (b : B ⟶ picardScheme p) (w : B ⟶ H)
    (hw : w ≫ effectiveDivisorAbelMorphism p r = b) :
    let b₀ := transportPicardMorphism p t e b
    (∃ w₀ : (Over.pullback t).obj B ⟶ H₀, w₀ ≫ effectiveDivisorAbelMorphism X.hom r₀ = b₀) ∧
      HasDivisorFamily X.hom d b₀ := by
  let β := effectiveDivisorAbelMorphism p r
  let β' := baseChangedAbel p t r
  let β₀ := effectiveDivisorAbelMorphism X.hom r₀
  let P := picardSchemeBaseChangeIso p t
  let E := picardSchemeSourceIso e
  let D := degreeDivisorSchemeSourceIso e r₀ (relativeDivisorBaseChangeRepresentableBy p t r)
  let F := Over.pullback t
  let b₀ := transportPicardMorphism p t e b
  let w₀ := F.map w ≫ D.hom
  have hβ : β' ≫ P.hom = F.map β := effectiveDivisorAbelMorphism_baseChange p t r
  have hβ' : F.map β ≫ P.inv = β' := by rw [← hβ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hD : β' ≫ E.hom = D.hom ≫ β₀ := effectiveDivisorAbelMorphism_sourceIso e r₀
    (relativeDivisorBaseChangeRepresentableBy p t r)
  have hw₀ : w₀ ≫ β₀ = b₀ := by
    change (F.map w ≫ D.hom) ≫ β₀ = (F.map b ≫ P.inv) ≫ E.hom
    calc
      (F.map w ≫ D.hom) ≫ β₀ = F.map w ≫ (F.map β ≫ P.inv) ≫ E.hom := by
        rw [Category.assoc, ← hD, ← hβ']
      _ = (F.map (w ≫ β) ≫ P.inv) ≫ E.hom := by
        simp only [F.map_comp, Category.assoc]
      _ = (F.map b ≫ P.inv) ≫ E.hom := by rw [show w ≫ β = b from hw]
  have : IsClosedImmersion β₀.left := isClosedImmersion_abel_of_transport p t e r r₀
  let Z := r₀.homEquiv w₀
  have hcart := (mem_relativeEffectiveCartierSubfunctor_obj_iff X.hom).mp Z.val.property
  have hclass : effectiveDivisorPicardClass X.hom Z = (picardSchemeRepresentableBy X.hom).homEquiv b₀ := by
    rw [← hw₀]
    exact (homEquiv_comp_effectiveDivisorAbelMorphism X.hom r₀ w₀).symm
  refine ⟨⟨w₀, hw₀⟩, Z, hcart.isFinite, hcart.flat, congrFun Z.property, hclass, ?_⟩
  intro V y F
  have : IsClosedImmersion (effectiveDivisorAbelMorphism X.hom r₀).left := inferInstanceAs
    (IsClosedImmersion β₀.left)
  exact eq_pullback_divisor_iff_abelClass_eq X.hom r₀ b₀ y Z hclass F

end Family

#print axioms isClosedImmersion_abel_of_transport
#print axioms transport_abel_factorization_and_family

end
end Lemma42
