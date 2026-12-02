import Theorem13bStabilizerCompletion
import Theorem13bLocalInvariantDisk

/-! # A formal disk above a finite quotient gives a formal disk downstairs -/
open TauCeti PowerSeries IsLocalRing
open scoped Pointwise PowerSeries

namespace Theorem13
noncomputable section

variable {A S R G : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G A S]
  [Finite G] [FaithfulSMul A S] [IsNoetherianRing A] [Module.Finite A S]
  [Algebra.IsInvariant A S G]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
variable (p : Ideal A) (m : Ideal S) [m.IsMaximal] [m.LiesOver p]

private def conjugateAut {B D : Type*} [CommRing B] [CommRing D] (e : D ≃+* B) :
    RingAut B →* RingAut D where
  toFun g := (e.trans g).trans e.symm
  map_one' := RingEquiv.ext (fun x ↦ e.symm_apply_apply x)
  map_mul' g h := RingEquiv.ext fun x ↦ by
    change e.symm (g (h (e x))) = e.symm (g (e (e.symm (h (e x)))))
    rw [RingEquiv.apply_symm_apply]

include G

/-- If the completion at the chosen point upstairs is a formal disk over a complete DVR,
then the completed invariant ring is also a formal disk over that DVR. -/
theorem exists_equiv_completed_invariant_disk_of_complete_coeff
    (r : R →+* AdicCompletion p A)
    (e : R⟦X⟧ ≃+* AdicCompletion m S)
    (he : ∀ a : R, e (C a) = invariantCompletionMap p m (r a)) :
    ∃ d : R⟦X⟧ ≃+* AdicCompletion p A, ∀ a : R, d (C a) = r a := by
  let I := MulAction.stabilizer G m
  letI := stabilizerCompletionAction (A := A) (G := G) m
  let E := completionInvariantEquiv (G := G) p m
  let φ := (conjugateAut e).comp (stabilizerCompletionAut (A := A) (G := G) m)
  let H := φ.range
  let actionH : MulSemiringAction H R⟦X⟧ := MulSemiringAction.compHom (R⟦X⟧) H.subtype
  letI : MulSemiringAction H R⟦X⟧ := actionH
  letI : Finite H := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  let finiteH : Fintype H := Fintype.ofFinite H
  have faithfulH : FaithfulSMul H R⟦X⟧ := ⟨fun {_ _} hhk ↦ Subtype.ext (RingEquiv.ext hhk)⟩
  have hact (g : I) (x : R⟦X⟧) : φ.rangeRestrict g • x = e.symm (g • e x) := rfl
  have hfixed (x : R⟦X⟧) :
      x ∈ FixedPoints.subring (R⟦X⟧) H ↔ e x ∈ FixedPoints.subring (AdicCompletion m S) I := by
    rw [FixedPoints.mem_subring, FixedPoints.mem_subring]
    refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
    · exact e.symm.injective ((hact g x).symm.trans ((h (φ.rangeRestrict g)).trans
        (e.symm_apply_apply x).symm))
    · obtain ⟨g, rfl⟩ := φ.rangeRestrict_surjective g
      exact (hact g x).trans ((congrArg e.symm (h g)).trans (e.symm_apply_apply x))
  have hC (a : R) : e (C a) ∈ FixedPoints.subring (AdicCompletion m S) I := by
    rw [he]
    exact (E (r a)).property
  obtain ⟨d, hd, _⟩ := @exists_equiv_fixed_disk R H _ _ _ _ _ finiteH actionH faithfulH
    (fun g a ↦ FixedPoints.mem_subring.mp ((hfixed _).mpr (hC a)) g)
  let d₁ := (e.toRingHom.comp (FixedPoints.subring (R⟦X⟧) H).subtype).codRestrict
    (FixedPoints.subring (AdicCompletion m S) I) (fun x ↦ (hfixed x.val).mp x.property)
  have hd₁ : Function.Bijective d₁ := by
    refine ⟨fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), fun y ↦ ?_⟩
    refine ⟨⟨e.symm y.val, (hfixed _).mpr ?_⟩, ?_⟩
    · simpa only [e.apply_symm_apply] using y.property
    · exact Subtype.ext (e.apply_symm_apply y.val)
  refine ⟨(d.trans (RingEquiv.ofBijective d₁ hd₁)).trans E.symm, fun a ↦ ?_⟩
  apply E.injective
  change E (E.symm (d₁ (d (C a)))) = _
  rw [E.apply_symm_apply]
  apply Subtype.ext
  change e ((d (C a)).val) = (E (r a)).val
  rw [hd, he, completionInvariantEquiv_val]

/-- The invariant disk identification fixes the images of original coefficients. -/
theorem exists_equiv_completed_invariant_disk (r : R →+* A)
    (e : R⟦X⟧ ≃+* AdicCompletion m S)
    (he : ∀ a : R, e (C a) = AdicCompletion.of m S (algebraMap A S (r a))) :
    ∃ d : R⟦X⟧ ≃+* AdicCompletion p A, ∀ a : R, d (C a) = AdicCompletion.of p A (r a) := by
  apply exists_equiv_completed_invariant_disk_of_complete_coeff (G := G) p m
    ((algebraMap A (AdicCompletion p A)).comp r) e
  intro a
  change e (C a) = invariantCompletionMap p m (AdicCompletion.of p A (r a))
  rw [he, invariantCompletionMap, AdicCompletion.mapₐ_of]
  rfl

#print axioms exists_equiv_completed_invariant_disk_of_complete_coeff
#print axioms exists_equiv_completed_invariant_disk

end
end Theorem13
