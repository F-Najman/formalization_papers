import IgusaMarkedTower
import IgusaDegreeDescentMaps

/-! # The supersingular contribution to Lemma 7.3 on one actual Igusa component -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass IgusaCountedCenters
open scoped IntermediateField
namespace IgusaMarkedTower.Mark
noncomputable section
universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
    (T : Mark K p N)

/-- Number of supersingular geometric points on the chosen connected component. -/
noncomputable def supersingularCount := Nat.card T.SupersingularPointsOn

theorem wild_degree (n : ℕ) :
    DegreeBound (K := K) (T.forget n) (T.supersingularCount * p^(2*(n+1))) := by
  apply IgusaCountedCenters.wild (T.forget n) (T.projection (n+1) ≫ T.inclusion)
    (fun z : T.SupersingularPointsOn => z.val) Subtype.val_injective p n Fact.out
    (T.oneVariable (n+1)) (T.oneVariable n) (T.stepQuotient n)
  intro z
  obtain ⟨s,α,h⟩ := z.property.2
  rw [← h]
  exact @IgusaTransportedPlace.wild_center K _ _ N _ T.tame T.fine p _ _ s.equation _ s.supersingular α T.point
    (by rw [h]; exact z.property.1) n (T.positive_integral n) (T.positive_integral (n+1))

theorem first_degree : DegreeBound (K := K) (T.projection 0) T.supersingularCount := by
  apply IgusaCountedCenters.tame (T.projection 0) T.inclusion T.baseMap
    (fun z : T.SupersingularPointsOn => z.val) Subtype.val_injective p _ Fact.out
    (Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)) (T.oneVariable 0) (T.quotient 0)
  intro z
  obtain ⟨s,α,h⟩ := z.property.2
  rw [← h]
  exact IgusaAbsoluteCenter.center K N T.tame T.fine p s.equation s.supersingular α T.point
    (by rw [h]; exact z.property.1) 0 T.base_integral (T.positive_integral 0) (T.projection_dominant 0)

/-- Corollary 7.4 on a marked component, using its full supersingular count at every step. -/
theorem projection_degree (n : ℕ) : DegreeBound (K := K) (T.projection n) (T.supersingularCount * p^n) := by
  induction n with
  | zero => simpa only [pow_zero,mul_one] using T.first_degree
  | succ n ih =>
    exact descent_step (T.forget n) (T.projection n) (T.projection (n+1)) (T.forget_projection n)
      (Fact.out : p.Prime) (T.stepQuotient n) (T.wild_degree n) ih

variable [DecidableEq K] (ζ : Additive (rootsOfUnity N K))

/-- The remaining point-containment statement for a prescribed primitive Weil pairing. -/
def ContainsPairingPoints : Prop := ∀ y : SupersingularPoints K p N T.tame ζ,
  y.val (closedPoint K) ∈ componentOpen K N T.tame T.fine T.point

omit [Fact p.Prime] [CharP K p] in
/-- Distinct geometric points over the ground field have distinct scheme-theoretic centers. -/
theorem supersingularPoint_injective :
    Function.Injective (fun y : SupersingularPoints K p N T.tame ζ => y.val (closedPoint K)) := by
  intro a b h
  apply Subtype.ext
  have H := (comp_eq_comp_iff_of_section (supersingularPoint_overField K p N T.tame ζ T.fine a)
    (supersingularPoint_overField K p N T.tame ζ T.fine b) (𝟙 _) (closedPoint K)).mpr h
  simpa only [Category.id_comp] using H

theorem count_ge_of_containment (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) (h : T.ContainsPairingPoints ζ) :
    (p-1)*IgusaGonality.principalIndex N ≤ 12 * T.supersingularCount := by
  let _ := T.finite_points
  let e (y : SupersingularPoints K p N T.tame ζ) : T.SupersingularPointsOn :=
    ⟨y.val (closedPoint K),h y,by
      obtain ⟨s,α,hy⟩ := y.property
      exact ⟨s,α.val,congrArg (fun f => f (closedPoint K)) hy⟩⟩
  have hi : Function.Injective e := fun a b he => T.supersingularPoint_injective ζ (congrArg Subtype.val he)
  have hc := Nat.card_le_card_of_injective e hi
  have hr := IgusaPrincipalMass.card_supersingularPoints (Fact.out : p.Prime) T.fine T.tame ζ hζ
  have hh := (eq_div_iff (by decide : (12 : ℚ) ≠ 0)).mp hr
  rw [← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ p from (Fact.out : p.Prime).one_lt.le)] at hh
  have he : Nat.card (SupersingularPoints K p N T.tame ζ)*12 = (p-1)*IgusaGonality.principalIndex N :=
    by exact_mod_cast hh
  rw [← he, mul_comm 12]
  exact Nat.mul_le_mul_right 12 hc

end
end IgusaMarkedTower.Mark
