import Mathlib.RingTheory.Valuation.Extension
import TauCeti.FieldTheory.FunctionField.Gonality.Basic

/-! # Residue field degrees for gonality specialization -/

namespace Theorem12.OpenSpecialization

open IsLocalRing

section ResidueDegree

variable {E F ΓE ΓF : Type*} [Field E] [Field F] [Algebra E F]
  [LinearOrderedCommGroupWithZero ΓE] [LinearOrderedCommGroupWithZero ΓF]
  (vE : Valuation E ΓE) (vF : Valuation F ΓF) [vE.HasExtension vF]

local notation "A" => vE.valuationSubring
local notation "B" => vF.valuationSubring

/-- A finite family of independent residues lifts to an independent family in the fraction field.
The coefficient of largest valuation can be made equal to one before reducing a relation. -/
theorem linearIndependent_of_residue {ι : Type*} [Fintype ι] (x : ι → B)
    (hx : LinearIndependent (ResidueField A) (fun i ↦ residue B (x i))) :
    LinearIndependent E (fun i ↦ (x i : F)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset ι) (vE ∘ g)
    ⟨i, Finset.mem_univ _⟩
  have hj0 : g j ≠ 0 := by
    intro hj0
    have h := hj i (Finset.mem_univ i)
    simp only [Function.comp_apply, hj0, map_zero, nonpos_iff_eq_zero] at h
    exact hi (vE.zero_iff.mp h)
  let c (k : ι) : A := ⟨g k / g j, (map_div₀ vE ..).trans_le
    ((div_le_one₀ (pos_iff_ne_zero.mpr (fun h ↦ hj0 (vE.zero_iff.mp h)))).mpr
      (hj k (Finset.mem_univ k)))⟩
  have hc : ∑ k, algebraMap A B (c k) * x k = 0 := by
    apply Subtype.ext
    change (algebraMap B F) (∑ k, algebraMap A B (c k) * x k) = (algebraMap B F) 0
    simp only [map_sum (algebraMap B F), map_mul, map_zero]
    change (∑ k, algebraMap E F (g k / g j) * (x k : F)) = 0
    simp_rw [map_div₀, div_eq_mul_inv, mul_right_comm (algebraMap E F (g _)),
      ← Finset.sum_mul, ← Algebra.smul_def, hg, zero_mul]
  have hr : ∑ k, residue A (c k) • residue B (x k) = 0 := by
    simpa only [map_sum, map_mul, map_zero, Algebra.smul_def,
      Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap] using
      congrArg (residue B) hc
  have h := Fintype.linearIndependent_iff.mp hx _ hr j
  have hcj : c j = 1 := Subtype.ext (div_self hj0)
  exact one_ne_zero (by simpa only [hcj, map_one] using h)

/-- A finite extension of valued fields bounds the dimension of the residue extension. -/
theorem residue_rank_le [FiniteDimensional E F] :
    Module.rank (ResidueField A) (ResidueField B) ≤ (Module.finrank E F : Cardinal) := by
  classical
  by_contra! h
  let n := Module.finrank E F + 1
  have hn : (n : Cardinal) ≤ Module.rank (ResidueField A) (ResidueField B) := by
    change ((Module.finrank E F + 1 : ℕ) : Cardinal) ≤ _
    rw [Nat.cast_add, Nat.cast_one, Cardinal.natCast_add_one_le_iff]
    exact h
  obtain ⟨s, hs, hlin⟩ := Module.le_rank_iff_exists_finset.mp hn
  choose x hxlift using fun i : s ↦ residue_surjective (R := B) i.val
  have hlin' : LinearIndependent (ResidueField A) (fun i : s ↦ residue B (x i)) := by
    rw [show (fun i : s ↦ residue B (x i)) = fun i : s ↦ i.val from funext hxlift]
    let f (i : s) : (↑s : Set (ResidueField B)) := ⟨i.val, i.property⟩
    exact hlin.linearIndependent.comp f (fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
  have hcard := (linearIndependent_of_residue vE vF x hlin').fintype_card_le_finrank
  simp [Fintype.card_coe, hs, n] at hcard

theorem residue_finite [FiniteDimensional E F] :
    FiniteDimensional (ResidueField A) (ResidueField B) :=
  Module.rank_lt_aleph0_iff.mp ((residue_rank_le vE vF).trans_lt Cardinal.natCast_lt_aleph0)

/-- The residue field degree of an extension of valuations is at most the field degree. -/
theorem residue_finrank_le [FiniteDimensional E F] :
    Module.finrank (ResidueField A) (ResidueField B) ≤ Module.finrank E F := by
  have := residue_finite vE vF
  exact_mod_cast (Module.finrank_eq_rank (ResidueField A) (ResidueField B)).trans_le
    (residue_rank_le vE vF)

end ResidueDegree

#print axioms linearIndependent_of_residue
#print axioms residue_finrank_le

end Theorem12.OpenSpecialization
