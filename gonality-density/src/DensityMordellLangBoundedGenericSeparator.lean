import DensityMordellLangBoundedCuttingEquations
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Adjoin.Basic

namespace GonalityDensity

/-- An integral linear combination of the algebra generators separates all
geometric points of a finite algebra, with coefficient sum bounded by the
square of the dimension of that algebra. -/
theorem exists_bounded_generic_separator {K A L σ : Type*}
    [Field K] [CharZero K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    [Module.Finite K A] [Fintype σ]
    (x : σ → A) (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ c : σ → ℕ, (∑ j, c j) ≤ (Module.finrank K A)^2 ∧
      Function.Injective (fun f : A →ₐ[K] L ↦ f (∑ j, (c j : K) • x j)) := by
  classical
  let H := A →ₐ[K] L
  letI : Fintype H := Fintype.ofFinite H
  let P := {p : H × H // p.1 ≠ p.2}
  let T (p : P) : A →ₗ[K] L := p.val.1.toLinearMap - p.val.2.toLinearMap
  have hp (p : P) : ∃ v : σ → K, (0 : A) + ∑ j, v j • x j ∉ (T p).ker := by
    have hex : ∃ j, p.val.1 (x j) ≠ p.val.2 (x j) := by
      by_contra! h
      apply p.property
      apply AlgHom.ext_of_adjoin_eq_top hx
      rintro _ ⟨j, rfl⟩
      exact h j
    obtain ⟨j,hj⟩ := hex
    refine ⟨Pi.single j 1, ?_⟩
    change T p (0 + ∑ i, (Pi.single j (1 : K) : σ → K) i • x i) ≠ 0
    simpa [T, Pi.single_apply, sub_ne_zero] using hj
  obtain ⟨c, hc, hAvoid⟩ :=
    exists_small_affine_combination_avoiding_submodules (0 : A) x (fun p ↦ (T p).ker) hp
  have hcard : Fintype.card P ≤ (Module.finrank K A)^2 := by
    have h₁ : Fintype.card P ≤ Fintype.card (H × H) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h₂ : Fintype.card H ≤ Module.finrank K A := by
      simpa only [Nat.card_eq_fintype_card] using card_algHom_le_finrank K A L
    rw [Fintype.card_prod] at h₁
    simpa only [pow_two] using h₁.trans (Nat.mul_le_mul h₂ h₂)
  refine ⟨c, hc.trans hcard, fun f g h ↦ ?_⟩
  by_contra hfg
  apply hAvoid ⟨(f,g),hfg⟩
  change f (0 + ∑ j, (c j : K) • x j) - g (0 + ∑ j, (c j : K) • x j) = 0
  rw [zero_add, sub_eq_zero]
  exact h

end GonalityDensity

#print axioms GonalityDensity.exists_bounded_generic_separator
