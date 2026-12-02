import IgusaTowerGonality
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
import Mathlib.FieldTheory.Galois.Abelian

/-! # Descent of the totally ramified supersingular places to intermediate fields -/
open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField
namespace IgusaDegreeDescent
noncomputable section

variable {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional F L]

theorem totalRamification_in_tower (E : IntermediateField F L) (P : Place k L)
    (h : P.IsTotallyRamified F) :
    P.IsTotallyRamified E ∧ (P.restrict k E).IsTotallyRamified F := by
  have hm := P.ramificationIdx_restrict_mul (k₁ := k) (F₁ := E) (F₀ := F)
  rw [h, ← Module.finrank_mul_finrank F E L] at hm
  rw [Nat.mul_comm (Module.finrank F E)] at hm
  have h₁ := Place.ramificationIdx_le_finrank (F := E) (P' := P)
  have h₂ := Place.ramificationIdx_le_finrank (F := F) (P' := P.restrict k E)
  have hd₁ : 0 < Module.finrank E L := Module.finrank_pos
  have hd₂ : 0 < Module.finrank F E := Module.finrank_pos
  constructor
  · apply Nat.le_antisymm h₁
    by_contra! hlt
    have := (Nat.mul_le_mul_left _ h₂).trans_lt (Nat.mul_lt_mul_of_pos_right hlt hd₂)
    omega
  · apply Nat.le_antisymm h₂
    by_contra! hlt
    have := (Nat.mul_le_mul_right _ h₁).trans_lt (Nat.mul_lt_mul_of_pos_left hlt hd₁)
    omega

/-- A function in an intermediate field of a finite abelian cover pays the
residual extension degree in the count of totally ramified places. -/
theorem intermediate_tame_bound [IsAlgClosed k] [IsAbelianGalois F L]
    (E : IntermediateField F L) (hE : IsFunctionField k E)
    (x : E) (hx : Transcendental k x) (hno : x ∉ Set.range (algebraMap F E))
    (S : Finset (Place k L)) (ht : ∀ P ∈ S, P.IsTotallyRamified F) :
    S.card * Module.finrank E L ≤ 2 * Module.finrank k⟮(x : L)⟯ L := by
  classical
  let v (P : Place k L) := P.restrict k E
  let U := S.image v
  have hi : Set.InjOn v S := by
    intro P hP Q _ hPQ
    exact Place.eq_of_isTotallyRamified k E (totalRamification_in_tower E P (ht P hP)).1 hPQ.symm |>.symm
  have hu : ∀ Q ∈ U, Q.IsTotallyRamified F := by
    intro Q hQ
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hQ
    exact (totalRamification_in_tower E P (ht P hP)).2
  have b := igusa_step_degree_bound hE (p := 2) (r := 0) Nat.prime_two hx hno U hu
    (by omega) (by intros; omega)
  simp only [Nat.mul_zero, pow_zero, mul_one, U, Finset.card_image_of_injOn hi] at b
  change _ ≤ 2 * Module.finrank k⟮algebraMap E L x⟯ L
  rw [IntermediateField.finrank_adjoin_simple_algebraMap, ← mul_assoc]
  exact Nat.mul_le_mul_right _ b

#print axioms intermediate_tame_bound
end
end IgusaDegreeDescent
