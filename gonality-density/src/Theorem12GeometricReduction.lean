import Theorem12ComponentMaps
import Theorem12PrincipalComponent

/-! # The finite-characteristic inequality of Theorem 1.2 -/
open AlgebraicGeometry CategoryTheory TauCeti
open IgusaMarkedTower IgusaPrincipalMass
open scoped MatrixGroups

namespace Theorem12
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p] [NeZero M]

/-- Every geometric component of the principal curve has the supersingular gonality bound. -/
theorem principal_geometric_gonality (T : Mark K p M) :
    (p-1)*modularIndex (CongruenceSubgroup.Gamma M) ≤
      12*(p^2+1)*gonality K T.base.functionField := by
  let g : Spec (.of K) ⟶ Spec (.of (ZMod p)) :=
    Spec.map (CommRingCat.ofHom (ZMod.castHom (dvd_refl p) K))
  have hk : (M : ZMod p) ≠ 0 :=
    (not_congr (ZMod.natCast_eq_zero_iff M p)).mpr
      ((not_congr (CharP.cast_eq_zero_iff K p M)).mp T.tame)
  have hc : Nat.card (ZMod p) = p^1 := by rw [Nat.card_eq_fintype_card, ZMod.card, pow_one]
  exact principal_component_bound_of_agreement T (componentFrobenius T g hk hc)
    (componentDiamond T) (componentFrobenius_functionField_degree T g hk hc)
    (componentFrobenius_eq_diamond T g hk hc)

/-- The reduction of XΓ in the quotient-field description of the paper. The assertion holds
for every permissible presentation by a principal cover and every geometric component. -/
theorem congruence_geometric_gonality (T : Mark K p M) (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    ((p:ℚ)-1)/(12*((p:ℚ)^2+1)) * modularIndex Γ ≤
      (gonality K (tameCongruenceField T (tameComponent_stable T) Γ) : ℚ) := by
  have H := tameCongruence_theorem12 T Γ hΓ (principal_geometric_gonality T)
  let d := gonality K (tameCongruenceField T (tameComponent_stable T) Γ)
  have h : ((p:ℚ)-1) * modularIndex Γ ≤ 12*((p:ℚ)^2+1)*d := by
    rw [← Nat.cast_one, ← Nat.cast_sub (Fact.out : p.Prime).one_le]
    exact_mod_cast H
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (h.trans_eq (mul_comm _ _))

local notation "Fpbar" => AlgebraicClosure (ZMod p)

/-- The supersingular count supplies a geometric principal component at every fine tame level. -/
theorem geometricMark_nonempty (hM : 3 ≤ M) (hp : ¬ p ∣ M) :
    Nonempty (Mark Fpbar p M) := by
  classical
  have hn := (not_congr (CharP.cast_eq_zero_iff Fpbar p M)).mpr hp
  obtain ⟨ζ,hζ⟩ := exists_primitiveWeilRoot_algClosure hp
  let A := SupersingularPoints Fpbar p M hn ζ
  have hm : (Nat.card A : ℚ) = _ := card_supersingularPoints (Fact.out : p.Prime) hM hn ζ hζ
  have hi : 0 < IgusaGonality.principalIndex M := by
    have h := modularIndex_pos (Γ := CongruenceSubgroup.Gamma M) (M := M) le_rfl
    rwa [modularIndex_eq_withCenter] at h
  have hpos : (1:ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ha : 0 < Nat.card A := by exact_mod_cast (show (0:ℚ) < Nat.card A by rw [hm]; positivity)
  obtain ⟨z⟩ := (Nat.card_pos_iff.mp ha).1
  obtain ⟨s,α,_⟩ := z.property
  exact ⟨⟨hn,hM,⟨s,α.val⟩⟩⟩

variable (p) (N : ℕ) (hN : 0 < N) (hp : ¬p ∣ N)

/-- One auxiliary principal level in the quotient description, including levels one and two. -/
def coverLevel : ℕ := (exists_primeTo_multiple hN (Fact.out : p.Prime) hp).choose

private theorem coverLevel_spec : 3 ≤ coverLevel p N hN hp ∧ N ∣ coverLevel p N hN hp ∧
    ¬p ∣ coverLevel p N hN hp := (exists_primeTo_multiple hN (Fact.out : p.Prime) hp).choose_spec

instance : NeZero (coverLevel p N hN hp) := ⟨by have := (coverLevel_spec p N hN hp).1; omega⟩

def reductionMark : Mark Fpbar p (coverLevel p N hN hp) :=
  (geometricMark_nonempty (coverLevel_spec p N hN hp).1 (coverLevel_spec p N hN hp).2.2).some

/-- Function field of the geometric reduction as a quotient of the principal modular curve,
as in the proof of Theorem 1.2 on page 7. -/
abbrev reducedCongruenceField (Γ : Subgroup SL(2, ℤ)) :=
  tameCongruenceField (reductionMark p N hN hp) (tameComponent_stable _) Γ

/-- The finite-characteristic assertion of Theorem 1.2 for any congruence group and good
prime. The principal cover, supersingular mark and the degree of Frobenius are all supplied. -/
theorem theorem12_geometricReduction (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) :
    ((p:ℚ)-1)/(12*((p:ℚ)^2+1)) * modularIndex Γ ≤
      (gonality Fpbar (reducedCongruenceField p N hN hp Γ) : ℚ) :=
  congruence_geometric_gonality (reductionMark p N hN hp) Γ
    ((gamma_le_of_dvd (coverLevel_spec p N hN hp).2.1).trans hΓ)

#print axioms principal_geometric_gonality
#print axioms congruence_geometric_gonality
#print axioms geometricMark_nonempty
#print axioms theorem12_geometricReduction

end
end Theorem12
