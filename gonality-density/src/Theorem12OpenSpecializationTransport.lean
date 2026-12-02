import Theorem12OpenSpecializationDVR

/-! # Transport of gonality across field isomorphisms -/

open Polynomial TauCeti
open scoped IntermediateField

namespace Theorem12.OpenSpecialization

noncomputable section

variable {k k' L L' : Type*} [Field k] [Field k'] [Field L] [Field L'] [Algebra k L] [Algebra k' L']
  (σ : k ≃+* k') (τ : L ≃+* L')
  (h : τ.toRingHom.comp (algebraMap k L) = (algebraMap k' L').comp σ.toRingHom)

include h

theorem transcendental_equiv_equiv_iff (x : L) :
    Transcendental k x ↔ Transcendental k' (τ x) := by
  rw [transcendental_iff, transcendental_iff]
  have heval (q : k[X]) : τ (aeval x q) = aeval (τ x) (q.map σ.toRingHom) :=
    map_aeval_eq_aeval_map h.symm q x
  constructor
  · intro hx p hp
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective σ.toRingHom σ.surjective p
    have hq : aeval x q = 0 := τ.injective (by rwa [map_zero, heval])
    rw [hx q hq, Polynomial.map_zero]
  · intro hx q hq
    have hp : aeval (τ x) (q.map σ.toRingHom) = 0 := by rw [← heval, hq, map_zero]
    exact Polynomial.map_injective σ.toRingHom σ.injective (by rw [hx _ hp, Polynomial.map_zero])

private theorem adjoin_toSubfield_map_equiv (x : L) :
    (k⟮x⟯.toSubfield).map τ.toRingHom = k'⟮τ x⟯.toSubfield := by
  have hbase : τ '' Set.range (algebraMap k L) = Set.range (algebraMap k' L') := by
    rw [← Set.range_comp]
    have hfun : τ ∘ algebraMap k L = algebraMap k' L' ∘ σ :=
      funext (fun c ↦ DFunLike.congr_fun h c)
    rw [hfun]
    exact σ.surjective.range_comp (algebraMap k' L')
  rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield,
    RingHom.map_field_closure, Set.image_union, Set.image_singleton]
  change Subfield.closure (τ '' Set.range (algebraMap k L) ∪ {τ x}) = _
  rw [hbase]

/-- A compatible change by isomorphisms of the ground field and function field preserves the
degree over the rational subfield. -/
theorem finrank_adjoin_eq_of_equiv_equiv (x : L) :
    Module.finrank k⟮x⟯ L = Module.finrank k'⟮τ x⟯ L' := by
  let e : k⟮x⟯ ≃+* k'⟮τ x⟯ :=
    (k⟮x⟯.toSubfield.toSubring.equivMapOfInjective τ.toRingHom τ.injective).trans
      (RingEquiv.subfieldCongr (adjoin_toSubfield_map_equiv σ τ h x))
  refine Algebra.finrank_eq_of_equiv_equiv e τ ?_
  ext a
  change τ (a : L) = (e a : L')
  rfl

/-- Gonality is invariant under compatible isomorphisms of the base and total fields. -/
theorem gonality_eq_of_equiv_equiv : gonality k L = gonality k' L' := by
  unfold gonality
  congr 1
  ext d
  constructor
  · rintro ⟨x, hx, hd⟩
    exact ⟨τ x, (transcendental_equiv_equiv_iff σ τ h x).mp hx,
      (finrank_adjoin_eq_of_equiv_equiv σ τ h x).symm.trans hd⟩
  · rintro ⟨y, hy, hd⟩
    refine ⟨τ.symm y, (transcendental_equiv_equiv_iff σ τ h _).mpr (by simpa using hy),
      (finrank_adjoin_eq_of_equiv_equiv σ τ h _).trans ?_⟩
    rwa [τ.apply_symm_apply]

#print axioms gonality_eq_of_equiv_equiv

end

end Theorem12.OpenSpecialization
