import X1191.CuspWidths
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Conj
import Mathlib.Tactic

/-!
# The cusps in the Γ¹(p) convention of Lemma 4.2(a)

The conjugation by S interchanges the two Γ₁ cusp conventions. In the
Γ¹ convention a nonzero numerator modulo p determines the cusp up to sign.
-/

namespace X1191.PrimeCusps

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open _root_.ModularGroup TauCeti
open scoped MatrixGroups Pointwise
set_option linter.unusedSectionVars false

noncomputable section

variable {p : ℕ} [Fact p.Prime]

private theorem half_eq_of_odd (hp : p ≠ 2) : p = 2 * ((p - 1) / 2) + 1 := by
  have h := (Fact.out : p.Prime).odd_of_ne_two hp
  obtain ⟨k, hk⟩ := h
  omega

/-- The preimage of Γ₁(p) under conjugation by S⁻¹. -/
abbrev group (p : ℕ) := CuspWidths.gammaUpperOne p

theorem conjugate :
    ConjAct.toConjAct (sl2zToPSL2R S) • (Gamma1 p).map sl2zToPSL2R =
      (group p).map sl2zToPSL2R := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul]
  simp only [inv_inv]
  constructor
  · rintro ⟨h, hh, he⟩
    refine ⟨S * h * S⁻¹, ?_, ?_⟩
    · change S⁻¹ * (S * h * S⁻¹) * (S⁻¹)⁻¹ ∈ Gamma1 p
      simpa [mul_assoc] using hh
    · rw [map_mul, map_mul, map_inv, he]
      group
  · rintro ⟨h, hh, rfl⟩
    change S⁻¹ * h * (S⁻¹)⁻¹ ∈ Gamma1 p at hh
    exact ⟨S⁻¹ * h * S, by simpa using hh, by simp⟩

theorem cusp_count (hp : p ≠ 2) : Nat.card ((group p).map sl2zToPSL2R).CuspOrbit = p - 1 := by
  rw [← Nat.card_congr (Subgroup.cuspOrbitConjEquiv conjugate)]
  exact card_cuspOrbit_Gamma1_of_prime hp

private instance : (group p).FiniteIndex := by unfold group CuspWidths.gammaUpperOne; infer_instance

private theorem orbit_eq_iff (g h : SL(2, ℤ)) :
    (group p).cuspOrbitOfSL2Z g = (group p).cuspOrbitOfSL2Z h ↔
      (Gamma1 p).cuspOrbitOfSL2Z (S⁻¹ * g) = (Gamma1 p).cuspOrbitOfSL2Z (S⁻¹ * h) := by
  rw [Subgroup.cuspOrbitOfSL2Z_eq_iff, Subgroup.cuspOrbitOfSL2Z_eq_iff]
  constructor
  · rintro ⟨k, hk, he⟩
    change S⁻¹ * k * (S⁻¹)⁻¹ ∈ Gamma1 p at hk
    exact ⟨S⁻¹ * k * S, by simpa using hk, by simpa [mul_assoc] using he⟩
  · rintro ⟨k, hk, he⟩
    refine ⟨S * k * S⁻¹, ?_, ?_⟩
    · change S⁻¹ * (S * k * S⁻¹) * (S⁻¹)⁻¹ ∈ Gamma1 p
      simpa [mul_assoc] using hk
    · simpa [mul_assoc] using he

/-- For a nonzero numerator the cusp class is exactly the residue of the
numerator modulo sign. -/
theorem orbit_eq_iff_of_nonzero (g h : SL(2, ℤ)) (ha : ((g 0 0 : ℤ) : ZMod p) ≠ 0) :
    (group p).cuspOrbitOfSL2Z g = (group p).cuspOrbitOfSL2Z h ↔
      ((h 0 0 : ℤ) : ZMod p) = g 0 0 ∨ ((h 0 0 : ℤ) : ZMod p) = -g 0 0 := by
  rw [orbit_eq_iff, cuspOrbitOfSL2Z_Gamma1_eq_iff]
  have entry (k : SL(2, ℤ)) (j : Fin 2) : (S⁻¹ * k) 1 j = -(k 0 j) := by
    simp [S_inv, coe_S, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  simp only [entry, Int.cast_neg, neg_neg]
  constructor
  · rintro ⟨j, h | h⟩
    · exact .inl (neg_inj.mp h.1)
    · exact .inr (neg_eq_iff_eq_neg.mp h.1)
  · rintro (hpos | hneg)
    · let j : ZMod p := ((h 0 1 : ℤ) - (g 0 1 : ℤ)) / (g 0 0 : ℤ)
      refine ⟨j.val, .inl ⟨congrArg Neg.neg hpos, ?_⟩⟩
      push_cast
      simp only [ZMod.natCast_zmod_val, j]
      field_simp
      ring
    · let j : ZMod p := (-((h 0 1 : ℤ) : ZMod p) - (g 0 1 : ℤ)) / (g 0 0 : ℤ)
      refine ⟨j.val, .inr ⟨neg_eq_iff_eq_neg.mpr hneg, ?_⟩⟩
      push_cast
      simp only [ZMod.natCast_zmod_val, j]
      field_simp
      ring

private def representative (i : Fin ((p - 1) / 2)) : SL(2, ℤ) :=
  ⟨!![(i.val : ℤ) + 1, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- `labelled i` is the cusp P_(i+1) of the manuscript. -/
def labelled (i : Fin ((p - 1) / 2)) := (group p).cuspOrbitOfSL2Z (representative i)

private def residue (i : Fin ((p - 1) / 2)) : ZMod p := (i.val + 1 : ℕ)

private theorem residue_val (i : Fin ((p - 1) / 2)) : (residue i).val = i.val + 1 :=
  ZMod.val_natCast_of_lt (by have := i.isLt; have := (Fact.out : p.Prime).two_le; omega)

private theorem representative_residue (i : Fin ((p - 1) / 2)) :
    (((representative i) 0 0 : ℤ) : ZMod p) = residue i := by
  change (((i.val : ℤ) + 1 : ℤ) : ZMod p) = ((i.val + 1 : ℕ) : ZMod p)
  push_cast
  rfl

private theorem residue_ne_zero (i : Fin ((p - 1) / 2)) : residue i ≠ 0 := by
  intro h
  have hc := residue_val i
  rw [h, ZMod.val_zero] at hc
  omega

/-- The cusp of σ is P_(i+1) exactly when its numerator is ±(i+1) modulo p. -/
theorem labelled_eq_orbit_iff (i : Fin ((p - 1) / 2)) (σ : SL(2, ℤ)) :
    labelled i = (group p).cuspOrbitOfSL2Z σ ↔
      ((σ 0 0 : ℤ) : ZMod p) = ((i.val + 1 : ℕ) : ZMod p) ∨
      ((σ 0 0 : ℤ) : ZMod p) = -((i.val + 1 : ℕ) : ZMod p) := by
  change _ ↔ ((σ 0 0 : ℤ) : ZMod p) = residue i ∨ ((σ 0 0 : ℤ) : ZMod p) = -residue i
  rw [← representative_residue i]
  exact orbit_eq_iff_of_nonzero (p := p) (representative i) σ
    (representative_residue i ▸ residue_ne_zero i)

private theorem exists_signed_residue (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∃ i : Fin ((p - 1) / 2), a = residue i ∨ a = -(residue i) := by
  have makeLabel (b : ZMod p) (h₁ : b ≠ 0) (h₂ : b.val ≤ ((p - 1) / 2)) :
      ∃ i : Fin ((p - 1) / 2), b = residue i := by
    have hpos : 0 < b.val := Nat.pos_of_ne_zero (by simpa using h₁)
    refine ⟨⟨b.val - 1, by omega⟩, ZMod.val_injective p ?_⟩
    rw [residue_val]
    dsimp
    omega
  by_cases small : a.val ≤ ((p - 1) / 2)
  · obtain ⟨i, h⟩ := makeLabel a ha small
    exact ⟨i, .inl h⟩
  · have hav := a.val_lt
    let : NeZero a := ⟨ha⟩
    have := half_eq_of_odd hp
    have hsmall : (-a).val ≤ ((p - 1) / 2) := by rw [ZMod.val_neg_of_ne_zero]; omega
    obtain ⟨i, h⟩ := makeLabel (-a) (neg_ne_zero.mpr ha) hsmall
    exact ⟨i, .inr (neg_eq_iff_eq_neg.mp h)⟩

/-- The labelled cusps are exactly those with numerator nonzero modulo p. -/
theorem orbit_mem_range_labelled_iff (hp : p ≠ 2) (σ : SL(2, ℤ)) :
    (group p).cuspOrbitOfSL2Z σ ∈ Set.range (labelled (p := p)) ↔ ((σ 0 0 : ℤ) : ZMod p) ≠ 0 := by
  constructor
  · rintro ⟨i, he⟩
    rcases (labelled_eq_orbit_iff i σ).mp he with hp | hn
    · rw [hp]; exact residue_ne_zero i
    · rw [hn]; exact neg_ne_zero.mpr (residue_ne_zero i)
  · intro hn
    obtain ⟨i, hi⟩ := exists_signed_residue hp _ hn
    exact ⟨i, (labelled_eq_orbit_iff i σ).mpr hi⟩

theorem labelled_injective : Function.Injective (labelled (p := p)) := by
  intro i j he
  obtain h | h := (orbit_eq_iff_of_nonzero (representative i) (representative j)
    (representative_residue i ▸ residue_ne_zero i)).mp he
  · rw [representative_residue, representative_residue] at h
    have hh := congrArg ZMod.val h
    rw [residue_val, residue_val] at hh
    exact Fin.ext (by omega)
  · rw [representative_residue, representative_residue] at h
    let : NeZero (residue i) := ⟨residue_ne_zero i⟩
    have hh := congrArg ZMod.val h
    rw [ZMod.val_neg_of_ne_zero, residue_val, residue_val] at hh
    have := i.isLt
    have := j.isLt
    omega

/-- The complement has the same cardinality as the distinguished cusps. -/
theorem remaining_count (hp : p ≠ 2) : (Set.range (labelled (p := p)))ᶜ.ncard = ((p - 1) / 2) := by
  rw [Set.ncard_compl, cusp_count hp, Set.ncard_range_of_injective labelled_injective, Nat.card_fin]
  have := half_eq_of_odd hp
  omega

end

end X1191.PrimeCusps
