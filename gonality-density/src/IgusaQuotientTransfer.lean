import IgusaComponentQuotients

/-! # Quotient inequalities using the diagonal sign in the actual kernel -/
open TauCeti
open scoped IntermediateField MatrixGroups
namespace IgusaGonality
noncomputable section

variable {k L G : Type*} [Field k] [Field L] [Algebra k L] [Group G] [Finite G]

/-- A nonidentity element of the kernel inside H suffices for the degree upper bound
used in inequality (7.1). -/
theorem quotient_degree_index_le (ρ : G →* (L ≃ₐ[k] L)) (H : Subgroup G)
    {a : G} (ha : a ∈ H) (hker : ρ a = 1) (hne : a ≠ 1)
    {s : ℕ} (hsize : Nat.card G = 2*s) :
    Module.finrank (IntermediateField.fixedField (H.map ρ)) L * H.index ≤ s := by
  let ψ := ρ.subgroupMap H
  let A := H.map ρ
  let _ : Finite A := Finite.of_surjective ψ (ρ.subgroupMap_surjective H)
  let _ := Fintype.ofFinite A
  have hd : Module.finrank (IntermediateField.fixedField A) L = Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card A L
  let a' : ψ.ker := ⟨⟨a,ha⟩, Subtype.ext hker⟩
  have hne' : a' ≠ 1 := fun h => hne (congrArg (fun x : ψ.ker => (x.val : G)) h)
  let _ : Nontrivial ψ.ker := ⟨⟨a',1,hne'⟩⟩
  have hcard : 2 ≤ Nat.card ψ.ker := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have he := Subgroup.card_ker_mul_card_of_surjective (ρ.subgroupMap_surjective H)
  have hh : 2 * Nat.card A ≤ Nat.card H := (Nat.mul_le_mul_right _ hcard).trans he.le
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← hsize, ← H.card_mul_index, hd, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hh

/-- Transferring a linear gonality estimate from a cover to a fixed field requires only
an upper bound on the degree of the quotient map. -/
theorem transfer_lower_bound (hL : IsFunctionField k L) (ρ : G →* (L ≃ₐ[k] L)) (H : Subgroup G)
    {s c b : ℕ} (hfull : c*s ≤ b*gonality k L)
    (hdeg : Module.finrank (IntermediateField.fixedField (H.map ρ)) L * H.index ≤ s) :
    c*H.index ≤ b*gonality k (IntermediateField.fixedField (H.map ρ)) := by
  let A := IntermediateField.fixedField (H.map ρ)
  let d := Module.finrank A L
  let _ : Finite (H.map ρ) := Finite.of_surjective (ρ.subgroupMap H) (ρ.subgroupMap_surjective H)
  have hpos : 0 < d := Module.finrank_pos
  have hu := gonality_le_fixedField_degree_mul hL ρ H
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    d*(c*H.index) = c*(d*H.index) := by ring
    _ ≤ c*s := Nat.mul_le_mul_left c hdeg
    _ ≤ b*gonality k L := hfull
    _ ≤ b*(d*gonality k A) := Nat.mul_le_mul_left b hu
    _ = _ := by ring

end
end IgusaGonality
