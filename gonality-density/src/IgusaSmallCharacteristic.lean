import IgusaPrimitiveChartFormalGroup
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Transverse supersingular Weierstrass families in characteristics two and three

Deform one Weierstrass coefficient over the formal disc. For every supersingular
special fibre the Hasse coefficient of the displayed family is the uniformizer.
The resulting primitive Igusa chart is totally ramified at all positive levels.
-/

open TauCeti IsLocalRing
open scoped PowerSeries
universe u

namespace IgusaSmallCharacteristic
noncomputable section
variable {K : Type u} [Field K] (W : WeierstrassCurve K)

/-- Vary the coefficient of `xy` by the disc parameter. -/
def familyTwo : WeierstrassCurve K⟦X⟧ :=
  { W.map PowerSeries.C with a₁ := PowerSeries.C W.a₁ + PowerSeries.X }

/-- Vary the coefficient of `x²` by the disc parameter. -/
def familyThree : WeierstrassCurve K⟦X⟧ :=
  { W.map PowerSeries.C with a₂ := PowerSeries.C W.a₂ + PowerSeries.X }

@[simp] theorem special_two : (familyTwo W).map PowerSeries.constantCoeff = W := by
  ext <;> simp [familyTwo]

@[simp] theorem special_three : (familyThree W).map PowerSeries.constantCoeff = W := by
  ext <;> simp [familyThree]

theorem elliptic_of_special {V : WeierstrassCurve K⟦X⟧}
    (h : V.map PowerSeries.constantCoeff = W) [W.IsElliptic] : V.IsElliptic := by
  constructor
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [← WeierstrassCurve.map_Δ, h]
  exact W.isUnit_Δ

instance [W.IsElliptic] : (familyTwo W).IsElliptic := elliptic_of_special W (special_two W)
instance [W.IsElliptic] : (familyThree W).IsElliptic := elliptic_of_special W (special_three W)

variable [W.IsElliptic]

theorem hasse_two [CharP K 2] (h : W.IsSupersingular 2) :
    PowerSeries.coeff 1 (familyTwo W).formalGroup.invariantDifferential = PowerSeries.X := by
  have ha := W.j_eq_zero_iff_of_char_two.mp (W.isSupersingular_iff_j_eq_zero_of_char_two.mp h)
  rw [WeierstrassCurve.coeff_one_invariantDifferential_formalGroup]
  simp [familyTwo, ha]

theorem hasse_three [CharP K 3] (h : W.IsSupersingular 3) :
    PowerSeries.coeff 2 (familyThree W).formalGroup.invariantDifferential = PowerSeries.X := by
  have hb := W.j_eq_zero_iff_of_char_three.mp (W.isSupersingular_iff_j_eq_zero_of_char_three.mp h)
  have hc : W.a₁ ^ 2 + W.a₂ = 0 := by
    simpa [WeierstrassCurve.b₂, show (4 : K) = 1 by linear_combination CharP.cast_eq_zero K 3] using hb
  rw [WeierstrassCurve.coeff_two_invariantDifferential_formalGroup]
  change PowerSeries.C W.a₁ ^ 2 + (PowerSeries.C W.a₂ + PowerSeries.X) = _
  rw [← add_assoc, ← map_pow, ← map_add, hc, map_zero, zero_add]

omit [W.IsElliptic] in
theorem supersingular_residue {V : WeierstrassCurve K⟦X⟧} [V.IsElliptic]
    (h : V.map PowerSeries.constantCoeff = W) (p : ℕ) (hs : W.IsSupersingular p) :
    (V.map (residue K⟦X⟧)).IsSupersingular p := by
  let e := PowerSeries.residueFieldOfPowerSeries (k := K)
  let := e.toRingHom.toAlgebra
  apply ((V.map (residue K⟦X⟧)).isSupersingular_baseChange_iff (p := p) K).mp
  change ((V.map (residue K⟦X⟧)).map e.toRingHom).IsSupersingular p
  rwa [WeierstrassCurve.map_map, show e.toRingHom.comp (residue K⟦X⟧) = PowerSeries.constantCoeff from rfl, h]

local instance discChar (q : ℕ) [CharP K q] : CharP K⟦X⟧ q :=
  charP_of_injective_ringHom PowerSeries.C_injective q

local instance residueChar (q : ℕ) [CharP K q] : CharP (ResidueField K⟦X⟧) q :=
  charP_of_injective_ringHom ((PowerSeries.residueFieldOfPowerSeries (k := K)).symm.toRingHom.injective) q

local instance discComplete : IsAdicComplete (maximalIdeal K⟦X⟧) K⟦X⟧ := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

open IgusaPrimitiveChart

/-- All primitive Igusa charts of the transverse binary family are DVRs of rank `2^r`. -/
theorem chart_two [CharP K 2] (h : W.IsSupersingular 2) (r : ℕ) :
    Chart (primitive (verschiebungSeries (familyTwo W).formalGroup 2) r) (2 ^ r) := by
  have hs := supersingular_residue W (special_two W) 2 h
  have hc := primitive_chart_of_supersingular (familyTwo W) 2 hs
    (by rw [show 2 - 1 = 1 by decide, hasse_two W h]; exact PowerSeries.irreducible_X) r
  simpa using hc

/-- All primitive Igusa charts of the transverse ternary family are DVRs of rank `2·3^r`. -/
theorem chart_three [CharP K 3] (h : W.IsSupersingular 3) (r : ℕ) :
    Chart (primitive (verschiebungSeries (familyThree W).formalGroup 3) r) (2 * 3 ^ r) := by
  apply primitive_chart_of_supersingular (familyThree W) 3 (supersingular_residue W (special_three W) 3 h)
  rw [show 3 - 1 = 2 by decide, hasse_three W h]
  exact PowerSeries.irreducible_X

end
end IgusaSmallCharacteristic
