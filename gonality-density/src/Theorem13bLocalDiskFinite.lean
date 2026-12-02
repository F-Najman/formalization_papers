import Theorem13bLocalEvaluation
import TauCeti.RingTheory.PowerSeries.Order

/-! # Finite degree of an adic map given by a distinguished coordinate -/

open PowerSeries IsLocalRing
open scoped PowerSeries
namespace Theorem13
noncomputable section

private def evalAlgHom {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (φ : A⟦X⟧ →+* B) (hφ : φ.comp C = algebraMap A B) : A⟦X⟧ →ₐ[A] B :=
  { toRingHom := φ
    commutes' a := by
      rw [PowerSeries.algebraMap_eq]
      exact RingHom.congr_fun hφ a }

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
local notation "D" => R⟦X⟧

/-- Substitution at a series whose reduction has finite order makes the target
disk finite over the new parameter disk, with rank bounded by that order. -/
theorem exists_diskFinite_of_parameter (u : D) (hum : u ∈ maximalIdeal D)
    (hu : u.map (residue R) ≠ 0) :
    ∃ s : D →+* D, s.comp C = C ∧ s X = u ∧
      s.Finite ∧
        @Module.finrank D D _ _ s.toAlgebra.toModule ≤ (u.map (residue R)).order.toNat := by
  obtain ⟨s, hsC, hsX⟩ := exists_powerSeriesHom_adic (maximalIdeal D) C u hum
  refine ⟨s, hsC, hsX, ?_⟩
  have hX : (X : D) ∈ maximalIdeal D := TauCeti.PowerSeries.X_mem_maximalIdeal
  obtain ⟨φ, hφC, hφX⟩ := exists_powerSeriesHom_adic (maximalIdeal D) s X hX
  have hφid : φ.comp (PowerSeries.map C) = RingHom.id D := by
    apply powerSeriesHom_ext_adic (maximalIdeal D)
    · intro a
      change φ ((PowerSeries.map C) (C a)) = C a
      rw [PowerSeries.map_C, show φ (C (C a)) = s (C a) from RingHom.congr_fun hφC _,
        show s (C a) = C a from RingHom.congr_fun hsC _]
    · change φ ((PowerSeries.map C) X) = X
      rwa [PowerSeries.map_X]
    · change φ ((PowerSeries.map C) X) ∈ maximalIdeal D
      rwa [PowerSeries.map_X, hφX]
  let g : D⟦X⟧ := u.map C - C X
  have hφg : φ g = 0 := by
    change φ (u.map C - C X) = 0
    rw [map_sub, show φ (u.map C) = u from RingHom.congr_fun hφid u,
      show φ (C X) = s X from RingHom.congr_fun hφC _, hsX, sub_self]
  let e := (TauCeti.PowerSeries.residueFieldEquiv (R := R)).symm
  have he : (residue D).comp PowerSeries.C = e.toRingHom.comp (residue R) := by
    ext a
    exact (TauCeti.PowerSeries.residueFieldEquiv_symm_residue a).symm
  have hg : g.map (residue D) = (u.map (residue R)).map e.toRingHom := by
    have hX0 : residue D X = 0 := (residue_eq_zero_iff X).mpr hX
    change (PowerSeries.map (residue D)) (u.map C - C X) = _
    rw [map_sub, PowerSeries.map_C, hX0, map_zero, sub_zero, ← RingHom.comp_apply,
      ← PowerSeries.map_comp, he, PowerSeries.map_comp, RingHom.comp_apply]
  have hg0 : g.map (residue D) ≠ 0 := by
    rw [hg]
    exact map_ne_zero_iff _ (PowerSeries.map_injective _ e.injective) |>.mpr hu
  let ψ := @evalAlgHom D D _ _ s.toAlgebra φ hφC
  have hψ : Function.Surjective ψ := by
    intro y
    exact ⟨y.map C, RingHom.congr_fun hφid y⟩
  have hψg : ψ g = 0 := hφg
  have h := @finite_rank_of_weierstrass_relation D _ _ _ g D _ s.toAlgebra ψ hψ hψg hg0
  rwa [hg, order_map_of_injective e.injective] at h

#print axioms exists_diskFinite_of_parameter
end
end Theorem13
