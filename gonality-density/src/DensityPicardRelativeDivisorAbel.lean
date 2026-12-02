import DensityPicardRelativeDivisorOpen
import DensityPicardNonspecialDirectImage
import DensityPicardCartierEvaluation

/-!
# The relative nonspecial divisor open in the Picard sheaf

The actual nonspecial open maps injectively to the relative fppf Picard sheaf.
On any test scheme, the universal divisor is recovered from its Abel class by
the evaluation ideal of its direct image.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  {d : ℕ} {H : Over (Spec (.of R))}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of R)) d).toFunctor.RepresentableBy H)

local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "W" => nonspecialDegreeDivisorOpen π r
local notation "H_W" => Over.mk (Scheme.Opens.ι W ≫ Over.hom H)
local notation "w" => genusDivisorOpenInclusion W
local notation "Pic" => relativePicardFppfSheaf f

set_option backward.isDefEq.respectTransparency false in
/-- The direct image of the actual divisor line bundle on any test of the
nonspecial open is invertible, and its canonical evaluation recovers the
divisor's ideal. -/
theorem nonspecialDegreeDivisorOpen_eval {T : Over (Spec (.of R))} (a : T ⟶ H_W) :
    let D := r.homEquiv (a ≫ w)
    let L := effectiveDivisorAssociatedLineBundle f D
    ∃ hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.left
        ((pushforward (pullback.fst T.hom f)).obj L.obj),
      D.val.val = abelEvaluationZeroIdeal (pullback.fst T.hom f) L hN := by
  let V : Over (Spec (.of R)) := H_W
  let X := pullback V.hom f
  let q : X ⟶ V.left := pullback.fst _ _
  let g : X ⟶ C := pullback.snd _ _
  let L := effectiveDivisorAssociatedLineBundle f (r.homEquiv w)
  have hproper : IsProper H.hom := isProper_singleDegreeDivisorRepresentative f d r
  have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have : IsLocallyNoetherian V.left :=
    LocallyOfFiniteType.isLocallyNoetherian (W).ι
  have h : IsPullback g q f V.hom := (IsPullback.of_hasPullback _ _).flip
  have hrange : Set.range (Over.Hom.left w) ⊆ (W : Set H.left) := le_of_eq (W).range_ι
  have hN : ∀ t : V.left, IsNonspecialRankOneAt q L.obj t :=
    (range_subset_nonspecialDegreeDivisorOpen_iff π r w).mp hrange
  let b := ((Over.pullback f).map a).left
  have hb : IsPullback b (pullback.fst T.hom f) q a.left :=
    Over.isPullback_pullback_map_left f a
  have hi := isInvertible_pushforward_pullback_of_nonspecial_of_finite_to_projectiveLine π h L hN hb
  have hL := effectiveDivisorAssociatedLineBundle_class_pullback f a (r.homEquiv w)
  rw [← r.homEquiv_comp, LineBundleClass.pullback_mk] at hL
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL
  have hNT := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.left).prop_of_iso
    ((pushforward (pullback.fst T.hom f)).mapIso e) hi
  exact ⟨hNT, effectiveDivisor_eq_abelEvaluationZeroIdeal _ hNT⟩

/-- The class of the universal divisor on the actual relative nonspecial open. -/
def nonspecialDegreeDivisorOpen_class : (Pic).obj.obj (op H_W) :=
  effectiveDivisorPicardClass f (r.homEquiv w)

theorem nonspecialDegreeDivisorOpen_class_map {T : Over (Spec (.of R))} (a : T ⟶ H_W) :
    (Pic).obj.map a.op (nonspecialDegreeDivisorOpen_class π r) =
      effectiveDivisorPicardClass f (r.homEquiv (a ≫ w)) := by
  rw [nonspecialDegreeDivisorOpen_class, effectiveDivisorPicardClass_map, r.homEquiv_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The actual Abel class of the nonspecial Hilbert open distinguishes all
of its points with values in an arbitrary test scheme. -/
theorem nonspecialDegreeDivisorOpen_class_injective {T : Over (Spec (.of R))} :
    Function.Injective (fun a : T ⟶ H_W ↦
      (Pic).obj.map a.op (nonspecialDegreeDivisorOpen_class π r)) := by
  intro a b hab
  change (Pic).obj.map a.op (nonspecialDegreeDivisorOpen_class π r) =
    (Pic).obj.map b.op (nonspecialDegreeDivisorOpen_class π r) at hab
  rw [nonspecialDegreeDivisorOpen_class_map, nonspecialDegreeDivisorOpen_class_map,
    effectiveDivisorPicardClass_eq_associatedLineBundle,
    effectiveDivisorPicardClass_eq_associatedLineBundle] at hab
  obtain ⟨hNa, hDa⟩ := nonspecialDegreeDivisorOpen_eval π r a
  obtain ⟨hNb, hDb⟩ := nonspecialDegreeDivisorOpen_eval π r b
  have h := abelEvaluationZeroIdeal_eq_of_fppfPicard_class f T _ _ hNa hNb hab
  apply Over.OverMorphism.ext
  apply (cancel_mono (W).ι).mp
  change (a ≫ w).left = (b ≫ w).left
  apply congrArg Over.Hom.left
  apply r.homEquiv.injective
  apply Subtype.ext
  apply Subtype.ext
  exact hDa.trans (h.trans hDb.symm)

#print axioms nonspecialDegreeDivisorOpen_eval
#print axioms nonspecialDegreeDivisorOpen_class
#print axioms nonspecialDegreeDivisorOpen_class_map
#print axioms nonspecialDegreeDivisorOpen_class_injective

end
end GonalityDensity
