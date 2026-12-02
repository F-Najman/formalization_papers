import Lemma42GoodModel
import DensityPicardPerfectFieldDescent
import DensityPicardDegreeComponentOpen

/-! # The Picard and effective-divisor representatives of the original field fibres -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {k : Type u} [Field k] [PerfectField k] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k))
  [IsProper q] [SmoothOfRelativeDimension 1 q] [GeometricallyIntegral q]

/-- The arithmetic field models used for the generic and residue curves. Each degree is
represented, and the neutral representative is the connected proper Jacobian. -/
structure ArithmeticFibrePicardModels : Type where
  degree : ∀ n : ℤ, HasPicardComponent q n
  full : HasPicardScheme q
  closed : letI := degree; letI := full; ∀ n : ℤ, IsClosedImmersion (picardComponentι q n).left
  openImmersion : letI := degree; letI := full; ∀ n : ℤ, IsOpenImmersion (picardComponentι q n).left
  proper : letI := degree; IsProper (picardComponent q 0).hom
  connected : letI := degree; ConnectedSpace (picardComponent q 0).left
  divisor : ∀ d : ℕ, (relativeEffectiveCartierDegreeSubfunctor q d).toFunctor.IsRepresentable

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Finite pencils on the original good model yield all the required representatives on
any perfect field fibre. -/
theorem nonempty_arithmeticFibrePicardModels_of_finite_pencil
    (π : Y ⟶ projectiveLine k) [IsFinite π] (hπ : π ≫ (projectiveLine k ↘ Spec (.of k)) = q) :
    Nonempty (ArithmeticFibrePicardModels q) := by
  let : Y.Over (Spec (.of k)) := ⟨q⟩
  have : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper q)
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k)) := inferInstanceAs (SmoothOfRelativeDimension 1 q)
  have : GeometricallyIntegral (Y ↘ Spec (.of k)) := inferInstanceAs (GeometricallyIntegral q)
  have : π.IsOver (Spec (.of k)) := ⟨hπ⟩
  let : PerfectField (IsLocalRing.ResidueField k) :=
    PerfectField.of_ringEquiv (RingEquiv.ofBijective (IsLocalRing.residue k)
      ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩)
  let h (n : ℤ) := Theorem11.hasPicardComponent_of_henselian_perfectResidue π n
  let : ∀ n : ℤ, HasPicardComponent (Y ↘ Spec (.of k)) n := h
  let : ∀ n : ℤ, HasPicardComponent q n := h
  let P := hasPicardScheme_of_represented_degree_components π
  let : HasPicardScheme (Y ↘ Spec (.of k)) := P
  let : HasPicardScheme q := P
  obtain ⟨J, ⟨rJ⟩⟩ := exists_picardComponentZeroAbelianScheme_over_perfectField π
  let e := (picardComponentRepresentableBy q 0).uniqueUpToIso rJ
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  have hProper : IsProper (picardComponent q 0).hom := by rw [← Over.w e.hom]; infer_instance
  have hConnected : GeometricallyConnected (picardComponent q 0).hom := by
    rw [← Over.w e.hom]
    infer_instance
  have hSmooth : Smooth (picardComponent q 0).hom := by rw [← Over.w e.hom]; infer_instance
  exact ⟨⟨h, P, isClosedImmersion_picardComponentι_of_finite_to_projectiveLine π,
    fun n ↦ isOpenImmersion_picardComponentι_of_finite_to_projectiveLine π n,
    hProper, GeometricallyConnected.connectedSpace _ (picardComponent q 0).hom.isOpenMap,
    degreeDivisor_isRepresentable_of_finite_to_projectiveLine π⟩⟩

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {C : Scheme.{u}} (p : C ⟶ Spec (.of R))
  [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]
  [Algebra R k]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The generic and residue fibres admit independent representatives over their
original ground fields. -/
theorem nonempty_arithmeticFibrePicardModels :
    Nonempty (ArithmeticFibrePicardModels (pullback.fst (Spec.algebraMap R k) p)) := by
  let C' := pullback (Spec.algebraMap R k) p
  let q := pullback.fst (Spec.algebraMap R k) p
  let : C.Over (Spec (.of R)) := ⟨p⟩
  let : C'.Over (Spec (.of k)) := ⟨q⟩
  have : IsProper (C ↘ Spec (.of R)) := inferInstanceAs (IsProper p)
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of R)) := inferInstanceAs (SmoothOfRelativeDimension 1 p)
  have : GeometricallyIntegral (C ↘ Spec (.of R)) := inferInstanceAs (GeometricallyIntegral p)
  obtain ⟨j, hj, hj'⟩ := Theorem11.exists_finite_pencil_goodModel (R := R) (X := C)
  have hpb : IsPullback (pullback.snd (Spec.algebraMap R k) p) (C' ↘ Spec (.of k))
      (C ↘ Spec (.of R)) (Spec.algebraMap R k) :=
    (IsPullback.of_hasPullback (Spec.algebraMap R k) p).flip
  obtain ⟨i, hi, hi'⟩ := exists_finite_to_projectiveLine_of_affine_baseChange hpb j
  exact nonempty_arithmeticFibrePicardModels_of_finite_pencil q i hi'.1

/-- The usual Picard scheme and effective-divisor schemes of a perfect field fibre. -/
def arithmeticFibrePicardModels : ArithmeticFibrePicardModels (pullback.fst (Spec.algebraMap R k) p) :=
  (nonempty_arithmeticFibrePicardModels p (k := k)).some

end
end Lemma42

#print axioms Lemma42.arithmeticFibrePicardModels
