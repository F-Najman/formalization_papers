import X1191.PrimeCusps

/-! The labelled cusps of Γ¹(191), specializing the odd-prime classification. -/

namespace X1191.CuspCount

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open _root_.ModularGroup TauCeti
open scoped MatrixGroups Pointwise

noncomputable section

local instance : Fact (Nat.Prime 191) := ⟨by norm_num⟩

/-- The preimage of Γ₁(191) under conjugation by S⁻¹. -/
abbrev group := CuspWidths.gammaUpperOne 191

theorem conjugate :
    ConjAct.toConjAct (sl2zToPSL2R S) • (Gamma1 191).map sl2zToPSL2R =
      group.map sl2zToPSL2R :=
  PrimeCusps.conjugate

theorem cusp_count : Nat.card (group.map sl2zToPSL2R).CuspOrbit = 190 :=
  PrimeCusps.cusp_count (by decide : 191 ≠ 2)

private instance : group.FiniteIndex := by unfold group CuspWidths.gammaUpperOne; infer_instance

theorem orbit_eq_iff_of_nonzero (g h : SL(2, ℤ)) (ha : ((g 0 0 : ℤ) : ZMod 191) ≠ 0) :
    group.cuspOrbitOfSL2Z g = group.cuspOrbitOfSL2Z h ↔
      ((h 0 0 : ℤ) : ZMod 191) = g 0 0 ∨ ((h 0 0 : ℤ) : ZMod 191) = -g 0 0 :=
  PrimeCusps.orbit_eq_iff_of_nonzero g h ha

/-- The cusp called P_(i+1) in the manuscript. -/
abbrev labelled (i : Fin 95) := PrimeCusps.labelled (p := 191) i

theorem labelled_eq_orbit_iff (i : Fin 95) (σ : SL(2, ℤ)) :
    labelled i = group.cuspOrbitOfSL2Z σ ↔
      ((σ 0 0 : ℤ) : ZMod 191) = ((i.val + 1 : ℕ) : ZMod 191) ∨
      ((σ 0 0 : ℤ) : ZMod 191) = -((i.val + 1 : ℕ) : ZMod 191) :=
  PrimeCusps.labelled_eq_orbit_iff (p := 191) i σ

theorem orbit_mem_range_labelled_iff (σ : SL(2, ℤ)) :
    group.cuspOrbitOfSL2Z σ ∈ Set.range labelled ↔ ((σ 0 0 : ℤ) : ZMod 191) ≠ 0 :=
  PrimeCusps.orbit_mem_range_labelled_iff (by decide : 191 ≠ 2) σ

theorem labelled_injective : Function.Injective labelled :=
  PrimeCusps.labelled_injective (p := 191)

theorem remaining_count : (Set.range labelled)ᶜ.ncard = 95 :=
  PrimeCusps.remaining_count (by decide : 191 ≠ 2)

end
end X1191.CuspCount
