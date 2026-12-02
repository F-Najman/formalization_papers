import TauCeti.RingTheory.AdicCompletion.MvPowerSeries
import Mathlib.RingTheory.Localization.Basic

/-!
# Completing a power series disk after localizing its constants
-/

open TauCeti
open scoped PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

variable {B : Type*} [CommRing B] (M : Submonoid B)

local notation "Bₗ" => Localization M
local notation "Disc" => Localization (M.map (PowerSeries.C : B →+* B⟦X⟧))

/-- Localize only the coefficient denominators in the formal power series disk. -/
abbrev localizedTateDisc := Disc

private def uconst : Bₗ →+* Disc :=
  IsLocalization.lift (M := M)
    (g := (algebraMap B⟦X⟧ Disc).comp PowerSeries.C)
    (fun b ↦ IsLocalization.map_units Disc
      (⟨PowerSeries.C (b : B), ⟨b, b.property, rfl⟩⟩ :
        M.map (PowerSeries.C : B →+* B⟦X⟧)))

private theorem uconst_algebraMap (b : B) :
    uconst M (algebraMap B Bₗ b) = algebraMap B⟦X⟧ Disc (PowerSeries.C b) :=
  IsLocalization.lift_eq _ _

/-- Coefficientwise localization extends to the ring obtained by inverting those constants. -/
def localizedTateDiscToPowerSeries : Disc →+* Bₗ⟦X⟧ :=
  IsLocalization.lift (M := M.map (PowerSeries.C : B →+* B⟦X⟧))
    (g := PowerSeries.map (algebraMap B Bₗ)) (by
      rintro ⟨x, b, hb, rfl⟩
      rw [PowerSeries.map_C]
      exact (IsLocalization.map_units Bₗ ⟨b, hb⟩).map PowerSeries.C)

@[simp] theorem localizedTateDiscToPowerSeries_algebraMap (x : B⟦X⟧) :
    localizedTateDiscToPowerSeries M (algebraMap B⟦X⟧ Disc x) =
      PowerSeries.map (algebraMap B Bₗ) x :=
  IsLocalization.lift_eq _ _

/-- The variable in the coefficient-localized disk. -/
abbrev localizedTateDiscParameter : Disc := algebraMap B⟦X⟧ Disc PowerSeries.X
/-- The ideal of the variable in the coefficient-localized disk. -/
abbrev localizedTateDiscIdeal : Ideal Disc := Ideal.span {(localizedTateDiscParameter M : Disc)}

private theorem tateLocalizedDisc_const_comp :
    (localizedTateDiscToPowerSeries M).comp (uconst M) = PowerSeries.C := by
  apply IsLocalization.ringHom_ext M
  apply RingHom.ext
  intro b
  change localizedTateDiscToPowerSeries M (uconst M (algebraMap B Bₗ b)) =
    PowerSeries.C (algebraMap B Bₗ b)
  rw [uconst_algebraMap, localizedTateDiscToPowerSeries_algebraMap, PowerSeries.map_C]

private theorem tateLocalizedDisc_constants_surj_mod_X :
    Function.Surjective ((Ideal.Quotient.mk (localizedTateDiscIdeal M)).comp (uconst M)) := by
  intro w
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨⟨f, x⟩, hy⟩ :=
    IsLocalization.surj (M.map (PowerSeries.C : B →+* B⟦X⟧)) y
  obtain ⟨b, hb, hx⟩ := x.property
  let bₘ : M := ⟨b, hb⟩
  let a := IsLocalization.mk' Bₗ (PowerSeries.constantCoeff f) bₘ
  refine ⟨a, ?_⟩
  have hUnit : IsUnit (Ideal.Quotient.mk (localizedTateDiscIdeal M) (algebraMap B⟦X⟧ Disc (x : B⟦X⟧))) :=
    (IsLocalization.map_units Disc x).map (Ideal.Quotient.mk (localizedTateDiscIdeal M))
  apply hUnit.mul_right_cancel
  simp only [RingHom.comp_apply, ← map_mul, hy]
  have hmult : uconst M a * algebraMap B⟦X⟧ Disc (x : B⟦X⟧) =
      algebraMap B⟦X⟧ Disc (PowerSeries.C (PowerSeries.constantCoeff f)) := by
    have h := congrArg (uconst M) (IsLocalization.mk'_spec Bₗ (PowerSeries.constantCoeff f) bₘ)
    rw [map_mul, uconst_algebraMap, uconst_algebraMap, hx] at h
    exact h
  rw [hmult]
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub, Ideal.mem_span_singleton]
  apply map_dvd _
  rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]

/-- Completing in the parameter after localizing the coefficients gives the formal power series
ring over the localized coefficients. The comparison extends coefficientwise localization. -/
theorem localizedTateDisc_completion_equiv :
    ∃ e : AdicCompletion (localizedTateDiscIdeal M) Disc ≃+* Bₗ⟦X⟧, ∀ x : Disc,
      e (AdicCompletion.of (localizedTateDiscIdeal M) Disc x) = localizedTateDiscToPowerSeries M x := by
  let z : Unit → Disc := fun _ ↦ localizedTateDiscParameter M
  have hTz (i : Unit) : localizedTateDiscToPowerSeries M (z i) = MvPowerSeries.X i := by
    cases i
    change localizedTateDiscToPowerSeries M (algebraMap B⟦X⟧ Disc PowerSeries.X) = PowerSeries.X
    rw [localizedTateDiscToPowerSeries_algebraMap, PowerSeries.map_X]
  have hI : Ideal.span (Set.range z) = localizedTateDiscIdeal M := by
    change Ideal.span (Set.range fun _ : Unit ↦ localizedTateDiscParameter M) = _
    rw [Set.range_const]
  exact ⟨adicCompletionEquivMvPowerSeries (tateLocalizedDisc_const_comp M) hTz hI
    (tateLocalizedDisc_constants_surj_mod_X M),
    adicCompletionEquivMvPowerSeries_of (tateLocalizedDisc_const_comp M) hTz hI
      (tateLocalizedDisc_constants_surj_mod_X M)⟩

#print axioms localizedTateDisc_completion_equiv

end
end NajmanSupersingular.YOneModel
