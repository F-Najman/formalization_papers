import Lemma43Intersection

/-! # Comparing Frobenius on the prime and degree-`e` residue fibres -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open Scheme

namespace SectionFive

noncomputable section

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
variable {C₀ B : Scheme.{u}} (c₀ : C₀ ⟶ Spec (.of k)) (g : B ⟶ Spec (.of k))
variable (hp : Nat.card k = p)

local notation "hₖ" => natCast_spec_eq_zero (CommRingCat.of k)
local notation "h₀" => natCast_eq_zero_of_hom c₀ hₖ

include hp in
private theorem primeIterateFrobenius_over (e : ℕ) :
    C₀.iterateFrobenius p h₀ e ≫ c₀ = c₀ := by
  have hOne : C₀.frobenius p h₀ ≫ c₀ = c₀ := by
    have h := qPowerFrobenius_over k c₀ 1 (by simpa using hp)
    rw [qPowerFrobenius_eq_iterated, Scheme.iterateFrobenius_one] at h
    exact h
  induction e with
  | zero => simp
  | succ e ih => rw [iterateFrobenius_succ, Category.assoc, hOne, ih]

/-- The `e`-fold prime Frobenius, base changed from a curve over the prime field. -/
def primeGeometricFrobeniusIterate (hp : Nat.card k = p) (e : ℕ) : pullback c₀ g ⟶ pullback c₀ g :=
  pullback.lift (pullback.fst c₀ g ≫ C₀.iterateFrobenius p h₀ e) (pullback.snd c₀ g)
    (by rw [Category.assoc, primeIterateFrobenius_over c₀ hp e, pullback.condition])

@[reassoc (attr := simp)]
theorem primeGeometricFrobeniusIterate_fst (e : ℕ) :
    primeGeometricFrobeniusIterate c₀ g hp e ≫ pullback.fst c₀ g =
      pullback.fst c₀ g ≫ C₀.iterateFrobenius p h₀ e := by
  simp [primeGeometricFrobeniusIterate]

@[reassoc (attr := simp)]
theorem primeGeometricFrobeniusIterate_snd (e : ℕ) :
    primeGeometricFrobeniusIterate c₀ g hp e ≫ pullback.snd c₀ g = pullback.snd c₀ g := by
  simp [primeGeometricFrobeniusIterate]

@[simp]
theorem primeGeometricFrobeniusIterate_zero :
    primeGeometricFrobeniusIterate c₀ g hp 0 = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

theorem primeGeometricFrobeniusIterate_one :
    primeGeometricFrobeniusIterate c₀ g hp 1 =
      baseChangedFrobenius g 1 (by simpa using hp : Nat.card k = p ^ 1) c₀ := by
  apply pullback.hom_ext <;> simp [qPowerFrobenius_eq_iterated]

theorem primeGeometricFrobeniusIterate_succ (e : ℕ) :
    primeGeometricFrobeniusIterate c₀ g hp (e + 1) =
      primeGeometricFrobeniusIterate c₀ g hp e ≫ primeGeometricFrobeniusIterate c₀ g hp 1 := by
  apply pullback.hom_ext
  · simp [iterateFrobenius_succ]
  · simp

/-- On the degree-`e` fibre, the field-size Frobenius identifies with the `e`-fold
prime Frobenius via the comparison over the geometric base. -/
@[reassoc]
theorem baseChangedFrobenius_comp_primeComparison
    {L : Type u} [Field L] [CharP L p] {Cq : Scheme.{u}}
    (cq : Cq ⟶ Spec (.of L)) (gq : B ⟶ Spec (.of L))
    (e : ℕ) (he : Nat.card L = p ^ e) (π : Cq ⟶ C₀)
    (E : pullback cq gq ⟶ pullback c₀ g)
    (hFst : E ≫ pullback.fst c₀ g = pullback.fst cq gq ≫ π)
    (hSnd : E ≫ pullback.snd c₀ g = pullback.snd cq gq) :
    baseChangedFrobenius gq e he cq ≫ E = E ≫ primeGeometricFrobeniusIterate c₀ g hp e := by
  apply pullback.hom_ext
  · simp only [Category.assoc, hFst, baseChangedFrobenius_fst_assoc,
      primeGeometricFrobeniusIterate_fst, qPowerFrobenius_eq_iterated]
    rw [iterateFrobenius_naturality _ _ π e, ← Category.assoc, ← Category.assoc, hFst]
  · simp [hSnd]

#print axioms primeGeometricFrobeniusIterate_succ
#print axioms baseChangedFrobenius_comp_primeComparison

end
end SectionFive
