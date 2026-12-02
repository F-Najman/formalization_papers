import IgusaComponentQuotients
import IgusaLevelThreeGonality

/-! # The fixed fields of actual Igusa-unit subgroups -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass IgusaCountedCenters
open scoped IntermediateField
namespace IgusaMarkedTower.Mark
noncomputable section
universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
    (T : Mark K p N)

private abbrev E := (componentFamily K N T.tame T.fine T.point).curve
private abbrev h := componentChar K N T.tame T.fine T.point p
private instance gens (n : ℕ) : Nonempty (IgusaOrdinaryScheme.generators T.E p T.h n) :=
  componentPrimitive_generatorNonempty K N T.tame T.fine p T.model.equation T.model.supersingular T.marking n
local instance (n : ℕ) : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Inverse pullback of geometric unit multiplication on the primitive divisor. -/
def unitEquiv (n : ℕ) : (ZMod (p^(n+1)))ˣ ≃* ((T.positive n).functionField ≃ₐ[T.baseImage n] (T.positive n).functionField) :=
  @IgusaResidualGalois.absoluteGroup T.base T.E p _ T.h T.base_integral n (T.positive_integral n) (T.gens n)

def unitAction (n : ℕ) : (ZMod (p^(n+1)))ˣ →* ((T.positive n).functionField ≃ₐ[K] (T.positive n).functionField) :=
  (AlgEquiv.restrictScalarsHom K).comp (T.unitEquiv n).toMonoidHom

theorem unitAction_injective (n : ℕ) : Function.Injective (T.unitAction n) :=
  (AlgEquiv.restrictScalarsHom_injective K).comp (T.unitEquiv n).injective

def unitFixed (n : ℕ) (H : Subgroup (ZMod (p^(n+1)))ˣ) : IntermediateField K (T.positive n).functionField :=
  IntermediateField.fixedField (H.map (T.unitAction n))

theorem baseImage_le_unitFixed (n : ℕ) (H : Subgroup (ZMod (p^(n+1)))ˣ) :
    T.baseImage n ≤ T.unitFixed n H := by
  intro z hz
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  rintro _ ⟨a,_,rfl⟩
  exact (T.unitEquiv n a).commutes (⟨z,hz⟩ : T.baseImage n)

theorem unitFixed_top (n : ℕ) : T.unitFixed n ⊤ = T.baseImage n := by
  apply le_antisymm _ (T.baseImage_le_unitFixed n ⊤)
  intro z hz
  apply (T.mem_baseImage n).mpr
  apply (@IgusaResidualGalois.absoluteFixed T.base T.E p _ T.h T.base_integral n
    (T.positive_integral n) (T.gens n) z).mp
  intro a
  exact (IntermediateField.mem_fixedField_iff _ _).mp hz (T.unitAction n a) ⟨a,Subgroup.mem_top _,rfl⟩

theorem unitFixed_degree (n : ℕ) (H : Subgroup (ZMod (p^(n+1)))ˣ) :
    Module.finrank (T.unitFixed n H) (T.positive n).functionField = Nat.card H := by
  classical
  let G := H.map (T.unitAction n)
  let _ : Finite G := Finite.of_surjective ((T.unitAction n).subgroupMap H)
    (MonoidHom.subgroupMap_surjective _ _)
  let _ := Fintype.ofFinite G
  change Module.finrank (IntermediateField.fixedField G) _ = _
  have hArtin : Module.finrank (IntermediateField.fixedField G) (T.positive n).functionField = Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card G (T.positive n).functionField
  refine hArtin.trans ?_
  exact Nat.card_congr (H.equivMapOfInjective (T.unitAction n) (T.unitAction_injective n)).symm.toEquiv

/-- Pullback along the quotient map gives a lower bound for gonality of every Igusa-unit fixed field. -/
theorem unitFixed_gonality_lower (n : ℕ) (H : Subgroup (ZMod (p^(n+1)))ˣ) :
    gonality K (T.positive n).functionField ≤ Nat.card H * gonality K (T.unitFixed n H) := by
  rw [← T.unitFixed_degree n H]
  exact IgusaGonality.gonality_le_fixedField_degree_mul (T.oneVariable n) (T.unitAction n) H

theorem unit_card_mul_index (n : ℕ) (H : Subgroup (ZMod (p^(n+1)))ˣ) :
    Nat.card H * H.index = (p^(n+1)).totient :=
  H.card_mul_index.trans ((Nat.card_eq_fintype_card).trans (ZMod.card_units_eq_totient _))

theorem unitFixed_relative_degree (n : ℕ) (H : Subgroup (ZMod (p^(n+1)))ˣ) :
    (T.baseImage n).relfinrank (T.unitFixed n H) = H.index := by
  have he := IntermediateField.relfinrank_mul_finrank_top (T.baseImage_le_unitFixed n H)
  rw [T.unitFixed_degree, T.baseImage_degree, ← unit_card_mul_index n H, mul_comm (Nat.card H)] at he
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he

/-- Pullback of a tame-base function to the unit quotient. -/
theorem unitFixed_gonality_upper (n : ℕ) (H : Subgroup (ZMod (p^(n+1)))ˣ) :
    gonality K (T.unitFixed n H) ≤ H.index * gonality K T.base.functionField := by
  let F := T.baseImage n
  let J := T.unitFixed n H
  have h : F ≤ J := T.baseImage_le_unitFixed n H
  let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let _ : IsScalarTower K F J := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hF : IsFunctionField K F := gonality_pos_iff.mp
    ((T.baseImage_gonality n).symm ▸ gonality_pos T.base_oneVariable)
  have he := T.unitFixed_relative_degree n H
  rw [IntermediateField.relfinrank_eq_finrank_of_le h] at he
  have hh := gonality_le_finrank_mul_gonality (F' := J) hF
  change gonality K J ≤ Module.finrank F J * gonality K F at hh
  have hRank : Module.finrank F J = H.index := he
  exact hh.trans_eq (congrArg₂ Nat.mul hRank (T.baseImage_gonality n))

/-- If pullback from the tame base attains the full gonality, it does so on every
intermediate Igusa-unit quotient. -/
theorem unitFixed_gonality_eq (n : ℕ) (H : Subgroup (ZMod (p^(n+1)))ˣ)
    (htop : gonality K (T.positive n).functionField = (p^(n+1)).totient * gonality K T.base.functionField) :
    gonality K (T.unitFixed n H) = H.index * gonality K T.base.functionField := by
  apply (T.unitFixed_gonality_upper n H).antisymm
  have h := T.unitFixed_gonality_lower n H
  rw [htop, ← unit_card_mul_index n H, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h Nat.card_pos

/-- Exact gonalities of every intermediate Igusa-unit quotient at tame level three
in characteristic two, including the full tower and its tame base. -/
theorem binary_three_unitFixed_gonality {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    (M : Mark k 2 3) (n : ℕ) (H : Subgroup (ZMod (2^(n+1)))ˣ) :
    gonality k (M.unitFixed n H) = H.index := by
  have he : gonality k (M.positive n).functionField = (2^(n+1)).totient * gonality k M.base.functionField := by
    rw [IgusaLevelThreeGonality.binary_gonality, IgusaLevelThreeGonality.gonality_base,
      Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos n)]
    simp
  simpa only [IgusaLevelThreeGonality.gonality_base, mul_one] using M.unitFixed_gonality_eq n H he

end
end IgusaMarkedTower.Mark
