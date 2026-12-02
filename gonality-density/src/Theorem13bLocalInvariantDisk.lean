import Theorem13bLocalDiskFinite
import Theorem13bLocalInvariantFinite
import Theorem13bLocalNorm
import TauCeti.RingTheory.KrullDimension.Integral
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! # The complete local invariant disk over a DVR -/

open PowerSeries IsLocalRing
open scoped PowerSeries
namespace Theorem13
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {R H : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [Group H] [Fintype H]
  [MulSemiringAction H R⟦X⟧] [FaithfulSMul H R⟦X⟧]
local notation "D" => R⟦X⟧

omit [IsAdicComplete (maximalIdeal R) R] [Fintype H] [FaithfulSMul H R⟦X⟧] in
private theorem disk_conjugate_order
    (hc : ∀ (h : H) (a : R), h • (C a : D) = C a) (h : H) :
    ((PowerSeries.map (residue R)) (h • (X : D))).order = 1 := by
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  let red := PowerSeries.map (residue R)
  have hker : RingHom.ker red = Ideal.span {(C r : D)} := by
    change RingHom.ker (PowerSeries.map (residue R)) = _
    have hk : RingHom.ker (residue R) = maximalIdeal R := Ideal.mk_ker
    rw [PowerSeries.ker_map_of_fg _ (IsNoetherian.noetherian _), hk, hr.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton]
  let e (g : H) := MulSemiringAction.toRingEquiv H D g
  have hp (g : H) (f : D) (hf : red f = 0) : red (e g f) = 0 := by
    apply RingHom.mem_ker.mp
    rw [hker, Ideal.mem_span_singleton]
    have hmem := RingHom.mem_ker.mpr hf
    rw [hker, Ideal.mem_span_singleton] at hmem
    obtain ⟨q, rfl⟩ := hmem
    exact ⟨e g q, by rw [map_mul]; congr 1; exact hc g r⟩
  have hX (g : H) : residue R (constantCoeff (e g X)) = 0 := by
    apply (residue_eq_zero_iff _).mpr
    change constantCoeff ((e g).toRingHom X) ∈ maximalIdeal R
    rw [← Ideal.mem_comap, ← TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff]
    have : IsLocalHom (e g).toRingHom := ⟨fun a ha ↦ by
      simpa using ha.map (e g).symm⟩
    exact map_nonunit (e g).toRingHom X TauCeti.PowerSeries.X_mem_maximalIdeal
  have hle (g : H) (f : D) : (red f).order ≤ (red (e g f)).order :=
    order_map_le_order_map_apply (σ := (e g).toRingHom) (residue_surjective (R := R)) (hp g) (hX g) f
  apply le_antisymm
  · have hh := hle h⁻¹ (h • (X : D))
    change (red (h • (X : D))).order ≤ (red (h⁻¹ • (h • (X : D)))).order at hh
    simpa [red, smul_smul, order_X] using hh
  · have hh := hle h X
    change (red (X : D)).order ≤ (red (h • (X : D))).order at hh
    simpa [red, order_X] using hh

/-- A faithful finite action by coefficient-ring automorphisms on the formal
disk over a complete DVR has a formal disk as its fixed ring, in arbitrary
residue characteristic. The coordinate is the orbit product of the original
parameter. -/
theorem exists_equiv_fixed_disk (hc : ∀ (h : H) (a : R), h • (C a : D) = C a) :
    ∃ e : D ≃+* FixedPoints.subring D H,
      (∀ a : R, (e (C a) : D) = C a) ∧ (e X : D) = TauCeti.orbitProd H (X : D) := by
  let red := PowerSeries.map (residue R)
  let u := TauCeti.orbitProd H (X : D)
  have hu (h : H) : h • u = u := TauCeti.smul_orbitProd H h X
  have ho : (red u).order = (Fintype.card H : ℕ∞) := by
    change (red (TauCeti.orbitProd H (X : D))).order = _
    rw [orbitProd_reduction_order (H := H)]
    simp [red, disk_conjugate_order hc]
  have hu0 : red u ≠ 0 := by
    intro h
    rw [h, order_zero] at ho
    exact ENat.natCast_ne_top _ ho.symm
  have hum : u ∈ maximalIdeal D := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      ← residue_eq_zero_iff, ← coeff_zero_eq_constantCoeff_apply, ← coeff_map]
    have hpos : (0 : ℕ∞) < (red u).order := by
      rw [ho]
      exact_mod_cast Fintype.card_pos (α := H)
    exact coeff_of_lt_order 0 hpos
  obtain ⟨s, hsC, hsX, hfinite, hle⟩ := exists_diskFinite_of_parameter u hum hu0
  have hsf (h : H) (x : D) : h • s x = s x := by
    let a := (MulSemiringAction.toRingHom H D h).comp s
    have e : s = a := by
      apply powerSeriesHom_ext_adic (maximalIdeal D)
      · intro r
        change s (C r) = h • s (C r)
        rw [show s (C r) = C r from RingHom.congr_fun hsC r, hc]
      · change s X = h • s X
        rw [hsX, hu]
      · exact hsX.symm ▸ hum
    exact (RingHom.congr_fun e x).symm
  have hinj : Function.Injective s :=
    s.injective_of_isIntegral_of_ringKrullDim_le hfinite.to_isIntegral le_rfl
  have hbound : @Module.finrank D D _ _ s.toAlgebra.toModule ≤ Fintype.card H := by
    change @Module.finrank D D _ _ s.toAlgebra.toModule ≤ (red u).order.toNat at hle
    simpa [ho] using hle
  obtain ⟨e, he⟩ := exists_equiv_fixed_of_ringHom s hinj hfinite hsf hbound
  exact ⟨e, fun a ↦ (he (C a)).trans (RingHom.congr_fun hsC a), (he X).trans hsX⟩

#print axioms exists_equiv_fixed_disk
end
end Theorem13
