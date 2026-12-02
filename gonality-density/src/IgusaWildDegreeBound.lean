import IgusaTowerGonality
import TauCeti.FieldTheory.FunctionField.Different.Divisor

/-! # The degree estimate using all qualifying places in an actual Galois step -/
open TauCeti
open scoped IntermediateField
namespace IgusaWildDegreeBound
noncomputable section

variable {k F L : Type*} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L]
    [Algebra k L] [IsScalarTower k F L] [FiniteDimensional F L] [IsGalois F L]

/-- At a positive wild step, the set of totally ramified places with at least the
supersingular different exponent is finite. -/
def places (hF : IsFunctionField k F) (p n : ℕ) (hp : p.Prime) : Finset (Place k L) := by
  classical
  let d := (p-1)*p^(2*(n+1))
  let s := {P : Place k L | P.IsTotallyRamified F ∧ d ≤ P.differentExponent k F}
  have hpos : 0 < d := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)
  have hs : s.Finite := (Place.finite_setOf_differentExponent_ne_zero (k' := k) (F' := L) k F hF).subset
    (fun P hP => (hpos.trans_le hP.2).ne')
  exact hs.toFinset

@[simp] theorem mem_places (hF : IsFunctionField k F) (p n : ℕ) (hp : p.Prime) (P : Place k L) :
    P ∈ places hF p n hp ↔ P.IsTotallyRamified F ∧ (p-1)*p^(2*(n+1)) ≤ P.differentExponent k F := by
  classical
  exact Set.Finite.mem_toFinset _

/-- Lemma 7.3's local estimate using the intrinsic finite set of wild places. -/
theorem degree_bound [IsAlgClosed k] (hF : IsFunctionField k F) (hL : IsFunctionField k L)
    (p n : ℕ) (hp : p.Prime) (hrank : Module.finrank F L = p) {z : L}
    (ht : Transcendental k z) (hz : z ∉ Set.range (algebraMap F L)) :
    (places (L := L) hF p n hp).card * p^(2*(n+1)) ≤ 2 * Module.finrank k⟮z⟯ L :=
  IgusaDegreeDescent.igusa_step_degree_bound hL hp ht hz (places hF p n hp)
    (fun P hP => ((mem_places hF p n hp P).mp hP).1) (fun _ => hrank)
    (fun P hP _ => ((mem_places hF p n hp P).mp hP).2)

/-- A single marked supersingular branch already forces the local non-descent bound. -/
theorem one_place_bound [IsAlgClosed k] (hF : IsFunctionField k F) (hL : IsFunctionField k L)
    (p n : ℕ) (hp : p.Prime) (hrank : Module.finrank F L = p) (P : Place k L)
    (hP : P.IsTotallyRamified F) (hd : P.differentExponent k F = (p-1)*p^(n+1)*p^(n+1))
    {z : L} (ht : Transcendental k z) (hz : z ∉ Set.range (algebraMap F L)) :
    p^(2*(n+1)) ≤ 2 * Module.finrank k⟮z⟯ L := by
  have hm : P ∈ places hF p n hp := (mem_places hF p n hp P).mpr ⟨hP, by
    rw [hd, two_mul, pow_add, Nat.mul_assoc]⟩
  have hcard := Finset.card_pos.mpr (show (places hF p n hp).Nonempty from ⟨P,hm⟩)
  exact (Nat.le_mul_of_pos_left _ hcard).trans (degree_bound hF hL p n hp hrank ht hz)

end
end IgusaWildDegreeBound
