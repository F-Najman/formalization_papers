import Lemma42Picard
import Theorem11GoodReduction

/-! # The Picard models for Lemma 4.2 over a Henselian DVR -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [PerfectField (IsLocalRing.ResidueField R)]
  {C : Scheme.{u}} (p : C ⟶ Spec (.of R))
  [hp : IsProper p] [hs : SmoothOfRelativeDimension 1 p] [hi : GeometricallyIntegral p]

include hp hs hi in
set_option backward.isDefEq.respectTransparency false in
/-- The good curve itself supplies the full separated Picard scheme, the smooth
proper Jacobian and its proper degree torsors. No pencil or section is input. -/
theorem goodCurve_picard_models :
    ∃ (h : ∀ n : ℤ, HasPicardComponent p n) (q : HasPicardScheme p),
      letI := h
      letI := q
      IsSeparated (picardScheme p).hom ∧ (∀ n : ℤ, IsProper (picardComponent p n).hom) ∧
        Smooth (picardComponent p 0).hom ∧ GeometricallyConnected (picardComponent p 0).hom := by
  let : C.Over (Spec (.of R)) := ⟨p⟩
  have : IsProper (C ↘ Spec (.of R)) := hp
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of R)) := hs
  have : GeometricallyIntegral (C ↘ Spec (.of R)) := hi
  obtain ⟨j, hj, hj'⟩ := Theorem11.exists_finite_pencil_goodModel (R := R) (X := C)
  obtain ⟨h, q, sep, proper⟩ := exists_separatedPicard_properDegrees j
  let : ∀ n : ℤ, HasPicardComponent p n := h
  obtain ⟨J, ⟨r⟩⟩ := exists_picardComponentZeroAbelianScheme_over_henselian_perfectResidue j
  let e := (picardComponentRepresentableBy p 0).uniqueUpToIso r
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  refine ⟨h, q, sep, proper, ?_, ?_⟩ <;> rw [← Over.w e.hom] <;> infer_instance

end
end Lemma42

#print axioms Lemma42.goodCurve_picard_models
