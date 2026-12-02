import Theorem11AgreementFrobenius

/-! # Transporting geometric agreement to the degree-`e` residue fibre -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open Scheme

namespace SectionFive

noncomputable section

variable {k K : Type} [Field k]
  [Field K] [Algebra k K]
  {C₀ : Scheme} (c₀ : C₀ ⟶ Spec (.of k))

local notation "g" => Spec.algebraMap k K
local notation "C" => pullback c₀ g
local notation "c" => pullback.snd c₀ g

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport the geometric agreement points and automorphism from the prime-field
fibre to the degree-`e` residue fibre. -/
theorem exists_transported_prime_agreement
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p]
    (e : ℕ) (he : Nat.card k = p ^ e)
    {k₀ : Type} [Field k₀] [CharP k₀ p]
    {Cprime : Scheme} (cprime : Cprime ⟶ Spec (.of k₀))
    (gprime : Spec (.of K) ⟶ Spec (.of k₀)) (hp : Nat.card k₀ = p)
    (π : C₀ ⟶ Cprime) (E : C ≅ pullback cprime gprime)
    (hFst : E.hom ≫ pullback.fst cprime gprime = pullback.fst c₀ g ≫ π)
    (hSnd : E.hom ≫ pullback.snd cprime gprime = c)
    {ι : Type*} (S : Finset ι) (x : ι → (Spec (.of K) ⟶ pullback cprime gprime))
    (hx : ∀ l, x l ≫ pullback.snd cprime gprime = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : pullback cprime gprime ⟶ pullback cprime gprime) [IsIso τ]
    (hτ : τ ≫ pullback.snd cprime gprime = pullback.snd cprime gprime)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ primeGeometricFrobeniusIterate cprime gprime hp e) :
    ∃ (y : ι → (Spec (.of K) ⟶ C)) (τq : C ⟶ C), IsIso τq ∧
      (∀ l, y l ≫ c = 𝟙 _) ∧
      (∀ l ∈ S, ∀ t ∈ S, l ≠ t →
        y l (IsLocalRing.closedPoint K) ≠ y t (IsLocalRing.closedPoint K)) ∧
      τq ≫ c = c ∧
      (∀ l ∈ S, y l ≫ τq = y l ≫ baseChangedFrobenius g e he c₀) := by
  let y : ι → (Spec (.of K) ⟶ C) := fun l ↦ x l ≫ E.inv
  let τq : C ⟶ C := E.hom ≫ τ ≫ E.inv
  have hInv : E.inv ≫ c = pullback.snd cprime gprime := by
    rw [← hSnd, Iso.inv_hom_id_assoc]
  have hy : ∀ l, y l ≫ c = 𝟙 _ := fun l ↦ by
    dsimp only [y]
    rw [Category.assoc, hInv, hx]
  have hτq : τq ≫ c = c := by
    dsimp only [τq]
    rw [Category.assoc, Category.assoc, hInv, hτ, hSnd]
  have hyDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      y l (IsLocalRing.closedPoint K) ≠ y t (IsLocalRing.closedPoint K) := by
    intro l hl t ht hlt hyEq
    apply hDistinct l hl t ht hlt
    have hl' : y l ≫ E.hom = x l := by simp [y]
    have ht' : y t ≫ E.hom = x t := by simp [y]
    rw [← hl', ← ht']
    exact congrArg E.hom hyEq
  have hyAgree : ∀ l ∈ S, y l ≫ τq = y l ≫ baseChangedFrobenius g e he c₀ := by
    intro l hl
    have hF := baseChangedFrobenius_comp_primeComparison cprime gprime hp
      c₀ g e he π E.hom hFst hSnd
    apply (cancel_mono E.hom).mp
    simp only [y, τq, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc, hF]
    exact hAgree l hl
  have : IsIso τq := inferInstanceAs (IsIso (E.hom ≫ τ ≫ E.inv))
  exact ⟨y, τq, ‹IsIso τq›, hy, hyDistinct, hτq, hyAgree⟩

#print axioms exists_transported_prime_agreement

end
end SectionFive
