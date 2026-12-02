import Theorem11ArithmeticPicard
import DensityPicardClosedAbelToNeutral
import TauCeti.AlgebraicGeometry.Descent.Proper

/-! # Properness of every represented Picard component without a rational section -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Pull back along the curve itself. Its diagonal gives a section, so twisting
identifies the degree-`d` component with the proper Jacobian on the cover.
Properness then descends. -/
theorem isProper_picardDegree {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    (d : ℤ) [HasPicardComponent f 0] [HasPicardComponent f d]
    [IsProper (picardComponent f 0).hom] : IsProper (picardComponent f d).hom := by
  let q := pullback.fst f f
  let δ : X ⟶ pullback f f := pullback.lift (𝟙 X) (𝟙 X) rfl
  have hδ : δ ≫ q = 𝟙 X := pullback.lift_fst _ _ _
  let : HasPicardComponent q 0 := hasPicardComponent_baseChange_degree f f 0
  let : HasPicardComponent q d := hasPicardComponent_baseChange_degree f f d
  let e := picardDegreeComponentBaseChangeIso f f 0
  have : IsIso e.hom.left := (Over.forget X).map_isIso e.hom
  have : IsProper (picardComponent q 0).hom := by
    rw [← Over.w e.hom]
    exact inferInstanceAs (IsProper (e.hom.left ≫ pullback.snd (picardComponent f 0).hom f))
  have : IsProper (picardComponent q d).hom := isProper_picardComponent_of_section q δ hδ
  let e' := picardDegreeComponentBaseChangeIso f f d
  have : IsIso e'.inv.left := (Over.forget X).map_isIso e'.inv
  have hp : IsProper (pullback.snd (picardComponent f d).hom f) := by
    change IsProper ((Over.pullback f).obj (picardComponent f d)).hom
    rw [← Over.w e'.inv]
    infer_instance
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsProper)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (IsPullback.of_hasPullback (picardComponent f d).hom f).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hp

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
  [PerfectField (IsLocalRing.ResidueField R)] {C : Scheme.{u}}
  [C.Over (Spec (.of R))] [IsProper (C ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "f" => C ↘ Spec (CommRingCat.of R)

include π in
set_option backward.isDefEq.respectTransparency false in
/-- A good curve model with a finite pencil over a Henselian local base with
perfect residue field has a separated full Picard scheme and proper degree
components, even if the curve has no chosen section. -/
theorem exists_separatedPicard_properDegrees :
    ∃ (h : ∀ n : ℤ, HasPicardComponent f n) (p : HasPicardScheme f),
      letI := h
      letI := p
      IsSeparated (picardScheme f).hom ∧ ∀ d : ℤ, IsProper (picardComponent f d).hom := by
  let h (n : ℤ) := Theorem11.hasPicardComponent_of_henselian_perfectResidue π n
  let : ∀ n : ℤ, HasPicardComponent f n := h
  let p := hasPicardScheme_of_represented_degree_components π
  let : HasPicardScheme f := p
  obtain ⟨J, ⟨r⟩⟩ := exists_picardComponentZeroAbelianScheme_over_henselian_perfectResidue π
  let e := (picardComponentRepresentableBy f 0).uniqueUpToIso r
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  have : IsProper (picardComponent f 0).hom := by rw [← Over.w e.hom]; infer_instance
  exact ⟨h, p, isSeparated_picardScheme_of_proper_neutral π, fun d ↦ isProper_picardDegree f d⟩

end
end Lemma42

#print axioms Lemma42.isProper_picardDegree
#print axioms Lemma42.exists_separatedPicard_properDegrees
