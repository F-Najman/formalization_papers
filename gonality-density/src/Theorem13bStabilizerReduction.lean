import Theorem13bStabilizerDisk
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.RingHom.Quotient

/-! # Regularity of the special-fibre stalk under an invariant disk comparison -/
open TauCeti PowerSeries IsLocalRing
open scoped Pointwise PowerSeries

namespace Theorem13
noncomputable section

/-- Regularity of a quotient descends along a faithfully flat extension. -/
theorem regular_quotient_of_faithfullyFlat {L L' : Type u}
    [CommRing L] [CommRing L'] [Algebra L L'] [Module.FaithfullyFlat L L']
    (I : Ideal L) (h : IsRegularLocalRing (L' ⧸ I.map (algebraMap L L'))) :
    IsRegularLocalRing (L ⧸ I) := by
  let J := I.map (algebraMap L L')
  let B := L' ⧸ J
  let f : L ⧸ I →+* B := Ideal.quotientMap J (algebraMap L L') Ideal.le_comap_map
  let := f.toAlgebra
  have hf : (algebraMap L L').FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have : Module.FaithfullyFlat (L ⧸ I) B := RingHom.faithfullyFlat_algebraMap_iff.mp
    (RingHom.IsStableUnderBaseChange.quotientMap RingHom.FaithfullyFlat.isStableUnderBaseChange
      (algebraMap L L') I hf)
  exact TauCeti.IsRegularLocalRing.of_faithfullyFlat (S := B)

theorem regular_fibre_of_completed_disk {R L : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing L] [IsLocalRing L] [IsNoetherianRing L]
    (v : L) {r : R} (hr : Irreducible r)
    (e : R⟦X⟧ ≃+* AdicCompletion (maximalIdeal L) L)
    (he : e (C r) = algebraMap L (AdicCompletion (maximalIdeal L) L) (v)) :
    IsRegularLocalRing (L ⧸ Ideal.span {v}) := by
  let L' := AdicCompletion (maximalIdeal L) L
  let I : Ideal L := Ideal.span {v}
  let J := I.map (algebraMap L L')
  let B := L' ⧸ J
  have : Module.FaithfullyFlat L L' := AdicCompletion.faithfullyFlat_of_isLocalRing (S := L)
  let g := PowerSeries.map (residue R)
  have hg : RingHom.ker g = Ideal.span {(C r : R⟦X⟧)} := by
    change RingHom.ker (PowerSeries.map (residue R)) = _
    have hk : RingHom.ker (residue R) = maximalIdeal R := Ideal.mk_ker
    rw [PowerSeries.ker_map_of_fg _ (IsNoetherian.noetherian _), hk, hr.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton]
  have hJ : (RingHom.ker g).map e.toRingHom = J := by
    rw [hg, Ideal.map_span, Set.image_singleton]
    change Ideal.span {e (C r)} = (Ideal.span {v}).map (algebraMap L L')
    rw [Ideal.map_span, Set.image_singleton, he]
  let q := Ideal.quotientEquiv (RingHom.ker g) J e hJ.symm
  let d := g.quotientKerEquivOfSurjective (PowerSeries.map_surjective _ residue_surjective)
  exact regular_quotient_of_faithfullyFlat I (IsRegularLocalRing.of_ringEquiv (d.symm.trans q))

variable {A S R G : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G A S]
  [Finite G] [FaithfulSMul A S] [IsNoetherianRing A] [Module.Finite A S]
  [Algebra.IsInvariant A S G]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
variable (p : Ideal A) (m : Ideal S) [p.IsMaximal] [m.IsMaximal] [m.LiesOver p]

include G

/-- At a closed orbit admitting an upstairs formal disk that preserves the DVR coefficients,
the local ring of the fibre downstairs is regular. -/
theorem invariant_fibre_localization_regular_of_completed_disk (s : R →+* A)
    {r : R} (hr : Irreducible r)
    (e : R⟦X⟧ ≃+* AdicCompletion m S)
    (he : ∀ a : R, e (C a) = AdicCompletion.of m S (algebraMap A S (s a))) :
    IsRegularLocalRing (Localization.AtPrime p ⧸
      Ideal.span {algebraMap A (Localization.AtPrime p) (s r)}) := by
  let L := Localization.AtPrime p
  obtain ⟨d, hd⟩ := exists_equiv_completed_invariant_disk (G := G) p m s e he
  let E := AdicCompletion.equivMaximalIdealOfAtPrime p L
  apply regular_fibre_of_completed_disk (algebraMap A L (s r)) hr (d.trans E.toRingEquiv)
  change E (d (C r)) = _
  rw [hd, AdicCompletion.equivMaximalIdealOfAtPrime_of]
  rfl

#print axioms invariant_fibre_localization_regular_of_completed_disk
end
end Theorem13
