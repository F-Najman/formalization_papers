import DensityPicardPrimeToLevelWitt
import TauCeti.Analysis.Complex.FieldEmbedding
import Mathlib.RingTheory.Localization.Cardinality

/-! # A complex geometric generic field for the Witt trait -/

open Cardinal GonalityDensity
open scoped Cardinal
namespace Theorem12
noncomputable section

variable (p : ℕ) [Fact p.Prime]
local notation "κ" => AlgebraicClosure (ZMod p)
local notation "W" => geometricWittDVR p
local notation "K" => FractionRing (geometricWittDVR p)

theorem geometricWitt_charZero : CharZero W := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero W).mpr
  intro q hq
  by_cases h : q = p
  · subst q
    exact (WittVector.irreducible p (k := κ)).ne_zero
  · exact (isUnit_natCast_geometricWittDVR p q ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (fun H ↦ h ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).mp H).symm))).ne_zero

theorem geometricWitt_cardinal : #W = 𝔠 := by
  let e : W ≃ (ℕ → κ) := ⟨WittVector.coeff, WittVector.mk p, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hk : #κ ≤ ℵ₀ := (Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) κ).trans
    (max_le (mk_le_aleph0) le_rfl)
  rw [mk_congr e, mk_arrow, lift_id, lift_id, mk_nat, le_antisymm hk (aleph0_le_mk κ),
    aleph0_power_aleph0]

/-- Every complex coefficient can be viewed in the algebraic closure of the fraction
field of this mixed-characteristic trait, simultaneously and over the rationals. -/
theorem geometricWitt_complexEquiv :
    letI := geometricWitt_charZero p
    Nonempty (AlgebraicClosure K ≃ₐ[ℚ] ℂ) := by
  let := geometricWitt_charZero p
  have hK : #K = 𝔠 := (IsFractionRing.cardinalMk W K).trans (geometricWitt_cardinal p)
  apply TauCeti.Complex.nonempty_algEquiv
  apply le_antisymm
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max K (AlgebraicClosure K)).trans (max_le hK.le aleph0_le_continuum)
  · exact hK.ge.trans (mk_le_of_injective (algebraMap K (AlgebraicClosure K)).injective)

/-- A coefficient structure making the complex field algebraic over the trait's generic field. -/
theorem exists_geometricWitt_complexAlgebra :
    ∃ _ : Algebra K ℂ, Algebra.IsAlgebraic K ℂ := by
  let := geometricWitt_charZero p
  obtain ⟨e⟩ := geometricWitt_complexEquiv p
  let ι := e.toRingHom.comp (algebraMap K (AlgebraicClosure K))
  let _ := ι.toAlgebra
  let a : AlgebraicClosure K →ₐ[K] ℂ := ⟨e.toRingHom, fun _ ↦ rfl⟩
  refine ⟨ι.toAlgebra, ⟨fun z ↦ ?_⟩⟩
  obtain ⟨t,rfl⟩ := e.surjective z
  exact (Algebra.IsAlgebraic.isAlgebraic t).algHom a

#print axioms exists_geometricWitt_complexAlgebra
#print axioms geometricWitt_charZero
#print axioms geometricWitt_complexEquiv
end
end Theorem12
