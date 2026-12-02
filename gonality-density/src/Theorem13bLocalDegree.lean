import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # The degree comparison for a finite group of disk automorphisms -/

open Module

namespace Theorem13

section Fields
variable {K L H : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Group H]

/-- A faithful finite group of automorphisms of size equal to the degree has
no fixed elements beyond the ground field. -/
theorem mem_base_of_fixed_of_card_eq (ρ : H →* (L ≃ₐ[K] L))
    (hρ : Function.Injective ρ) (hd : Nat.card H = finrank K L)
    {x : L} (hx : ∀ h : H, ρ h x = x) :
    ∃ a : K, algebraMap K L a = x := by
  let S := IntermediateField.fixedField ρ.range
  have hc : Nat.card ρ.range = Nat.card H :=
    (Nat.card_congr (Equiv.ofInjective ρ hρ)).symm
  have hdS : finrank S L = finrank K L :=
    (IntermediateField.finrank_fixedField_eq_card ρ.range).trans (hc.trans hd)
  have hS : S = ⊥ := by
    apply IntermediateField.finrank_eq_one_iff.mp
    have e := finrank_mul_finrank K S L
    rw [← hdS] at e
    exact Nat.eq_of_mul_eq_mul_right finrank_pos (e.trans (one_mul _).symm)
  have hxS : x ∈ S := by
    intro g
    obtain ⟨h, hh⟩ := g.property
    change (g : L ≃ₐ[K] L) x = x
    rw [← hh]
    exact hx h
  rw [hS] at hxS
  exact IntermediateField.mem_bot.mp hxS


/-- The same degree comparison identifies integral fixed elements with the
integrally closed coefficient ring. -/
theorem mem_ring_of_integral_fixed_of_card_eq
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R K]
    [IsFractionRing R K] [Algebra R L] [IsScalarTower R K L]
    (ρ : H →* (L ≃ₐ[K] L)) (hρ : Function.Injective ρ) (hd : Nat.card H = finrank K L)
    {x : L} (hi : IsIntegral R x) (hx : ∀ h : H, ρ h x = x) :
    ∃ a : R, algebraMap R L a = x := by
  obtain ⟨y, hy⟩ := mem_base_of_fixed_of_card_eq ρ hρ hd hx
  let i := IsScalarTower.toAlgHom R K L
  have hiy : IsIntegral R y := (isIntegral_algHom_iff i (algebraMap K L).injective).mp
    (hy.symm ▸ hi)
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).mp hiy
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply R K L, ha, hy]⟩

end Fields

#print axioms mem_base_of_fixed_of_card_eq
#print axioms mem_ring_of_integral_fixed_of_card_eq

end Theorem13
