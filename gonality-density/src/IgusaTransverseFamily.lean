import IgusaLegendreDisc
import IgusaPrincipalMassLegendreFibres
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Weight

/-! # A transverse disc through every geometric supersingular Weierstrass curve -/

open TauCeti PowerSeries WeierstrassCurve IsLocalRing
open IgusaLegendreDisc IgusaSmallCharacteristic IgusaPrimitiveChart
open scoped PowerSeries
namespace IgusaTransverseFamily
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

local instance discChar : CharP K⟦X⟧ p := charP_of_injective_ringHom C_injective p
local instance residueChar : CharP (ResidueField K⟦X⟧) p :=
  charP_of_injective_ringHom (PowerSeries.residueFieldOfPowerSeries (k := K)).symm.toRingHom.injective p
local instance discComplete : IsAdicComplete (maximalIdeal K⟦X⟧) K⟦X⟧ := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

/-- A deformation over K⟦t⟧ specializing to the given equation, with a simple
Hasse zero, in every prime characteristic. -/
theorem exists_family (hs : W.IsSupersingular p) :
    ∃ V : WeierstrassCurve K⟦X⟧, V.map constantCoeff = W ∧
      Irreducible (coeff (p-1) V.formalGroup.invariantDifferential) := by
  by_cases hp : p = 2
  · subst p
    refine ⟨familyTwo W, special_two W, ?_⟩
    rw [show 2-1 = 1 by decide, hasse_two W hs]
    exact irreducible_X
  have hp' := (Fact.out : p.Prime)
  have h2 : (2:K) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
      (lt_of_le_of_ne hp'.two_le (Ne.symm hp))) ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h))
  obtain ⟨m, hm⟩ := hp'.odd_of_ne_two hp
  obtain ⟨l,c,hl₀,hl₁,hW⟩ := IgusaPrincipalMass.exists_legendre_model_of_isElliptic h2 W
  let : (legendre l).IsElliptic := (isElliptic_legendre_iff_ne_zero l h2).mpr ⟨hl₀, hl₁⟩
  have hs' : (legendre l).IsSupersingular p := by
    rw [← hW] at hs
    simpa using hs
  let c' := c.map (C : K →+* K⟦X⟧)
  let V := legendre (X+C l)
  refine ⟨c' • V, ?_, ?_⟩
  · rw [← map_variableChange, show V.map constantCoeff = legendre l by simp [V, map_legendre]]
    have hc : c'.map constantCoeff = c := by
      rw [show c' = c.map C from rfl, VariableChange.map_map,
        show constantCoeff.comp (C : K →+* K⟦X⟧) = RingHom.id K by ext x; simp,
        VariableChange.map_id]
    rwa [hc]
  · rw [VariableChange.coeff_invariantDifferential_formalGroup_smul V c' hp']
    exact (irreducible_isUnit_mul ((c'.u⁻¹.isUnit).pow (p-1))).mpr (hasse_irreducible l hm h2 hs')

/-- All levels of the transverse family have an Eisenstein primitive Igusa chart.
The residual point is the supplied supersingular equation. -/
theorem exists_family_charts (hs : W.IsSupersingular p) :
    ∃ V : WeierstrassCurve K⟦X⟧, V.map constantCoeff = W ∧
      V.IsElliptic ∧ ∀ r : ℕ,
        Chart (primitive (verschiebungSeries V.formalGroup p) r) ((p-1)*p^r) := by
  obtain ⟨V, hV, h⟩ := exists_family W p hs
  let : V.IsElliptic := elliptic_of_special W hV
  exact ⟨V, hV, inferInstance, primitive_chart_of_supersingular V p
    (supersingular_residue W hV p hs) h⟩

end
end IgusaTransverseFamily
