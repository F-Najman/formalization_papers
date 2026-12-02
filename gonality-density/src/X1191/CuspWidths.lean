import TauCeti.NumberTheory.Modular.ConjugateTranslation
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic

/-! The cusp-width calculation in the proof of Lemma 4.2, in Streng's
Γ¹ convention. The cusp represented by σ has numerator σ₀₀. -/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups
namespace X1191.CuspWidths

/-- Conjugate of Γ₁(p) by S, with upper-right entry zero modulo p. -/
def gammaUpperOne (p : ℕ) : Subgroup SL(2, ℤ) :=
  (Gamma1 p).comap (MulAut.conj S⁻¹).toMonoidHom

theorem mem_gammaUpperOne (p : ℕ) (g : SL(2, ℤ)) :
    g ∈ gammaUpperOne p ↔ (g 0 0 : ZMod p) = 1 ∧
      (g 1 1 : ZMod p) = 1 ∧ (g 0 1 : ZMod p) = 0 := by
  change S⁻¹ * g * (S⁻¹)⁻¹ ∈ Gamma1 p ↔ _
  have h : (↑(S⁻¹ * g * S) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![g 1 1, -g 1 0; -g 0 1, g 0 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [S_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
        ModularGroup.coe_S, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two] <;> simp
  rw [Gamma1_mem, inv_inv, h]
  change _ = 1 ∧ _ = 1 ∧ ((-g 0 1 : ℤ) : ZMod p) = 0 ↔ _
  simp [and_assoc, and_comm, and_left_comm]

/-- The positive-sign stabilizer criterion, before taking the least positive exponent. -/
theorem conjugate_translation_mem (p : ℕ) [Fact p.Prime] (σ : SL(2, ℤ)) (w : ℤ) :
    σ * T ^ w * σ⁻¹ ∈ gammaUpperOne p ↔
      (w : ZMod p) = 0 ∨ (σ 0 0 : ZMod p) = 0 := by
  rw [mem_gammaUpperOne, σ.coe_conj_T_zpow]
  change ((↑(1 - w * σ 0 0 * σ 1 0 : ℤ) : ZMod p) = 1 ∧
    (↑(1 + w * σ 0 0 * σ 1 0 : ℤ) : ZMod p) = 1 ∧
    (↑(w * σ 0 0 ^ 2 : ℤ) : ZMod p) = 0) ↔ _
  simp only [
    Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_pow, Int.cast_add,
    mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)]
  constructor
  · exact fun h ↦ h.2.2
  · rintro (h | h) <;> simp [h]

/-- For p≥5, the opposite lift of a parabolic translation never belongs to Γ¹(p). -/
theorem neg_translation_not_mem {p : ℕ} (hp : 5 ≤ p) (σ : SL(2, ℤ)) (w : ℤ) :
    -(σ * T ^ w * σ⁻¹) ∉ gammaUpperOne p := by
  intro h
  obtain ⟨h₁,h₂,_⟩ := (mem_gammaUpperOne p _).mp h
  simp [σ.coe_conj_T_zpow] at h₁ h₂
  have h4 : (4 : ZMod p) = 0 := by linear_combination -h₁ - h₂
  have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h4
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hd

/-- The signed cusp width equals p when p does not divide the numerator and
equals one otherwise. This is the least positive translation exponent. -/
theorem cusp_width {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (σ : SL(2, ℤ)) :
    IsLeast {n : ℕ | 0 < n ∧ (σ * T ^ (n : ℤ) * σ⁻¹ ∈ gammaUpperOne p ∨
        -(σ * T ^ (n : ℤ) * σ⁻¹) ∈ gammaUpperOne p)}
      (if (σ 0 0 : ZMod p) = 0 then 1 else p) := by
  simp only [neg_translation_not_mem hp, or_false, conjugate_translation_mem, Int.cast_natCast,
    ZMod.natCast_eq_zero_iff]
  by_cases h : (σ 0 0 : ZMod p) = 0
  · simp [h, IsLeast, lowerBounds]
    omega
  · simp only [h, or_false, ite_false, Set.mem_ofPred_eq]
    refine ⟨⟨by omega, dvd_rfl⟩, ?_⟩
    exact fun _ hm ↦ Nat.le_of_dvd hm.1 hm.2

#print axioms cusp_width
end X1191.CuspWidths
