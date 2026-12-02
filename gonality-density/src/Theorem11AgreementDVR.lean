import Theorem11Agreement

/-! # Agreement on the geometric residue fibres of a DVR model -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Theorem11

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme} (f : X ⟶ Spec (.of R))

local notation "κ" => IsLocalRing.ResidueField R
local notation "dₗ[" R "," L "]" => SectionFive.residueExtensionBase (R := R) (k := L)
local notation "cₗ[" R "," L "," f "]" => pullback.fst dₗ[R,L] f

variable {k K : Type} [Field k] [Field K]
  [Algebra (IsLocalRing.ResidueField R) k] [Algebra (IsLocalRing.ResidueField R) K]
  [Algebra k K] [IsScalarTower (IsLocalRing.ResidueField R) k K]

local notation "g" => Spec.algebraMap k K
local notation "gprime" => Spec.algebraMap κ K

private theorem residueBase_comp :
    g ≫ dₗ[R,k] = dₗ[R,K] := by
  change Spec.algebraMap k K ≫ (Spec.algebraMap κ k ≫ Spec.algebraMap R κ) = _
  rw [← Category.assoc]
  congr 1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq κ k K]

/-- Passing through a residue extension gives the same geometric fibre as direct pullback. -/
def residueExtensionGeometricIso :
    pullback (cₗ[R,k,f]) g ≅ pullback (dₗ[R,K]) f :=
  pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso (dₗ[R,k]) f g ≪≫
    pullback.congrHom (residueBase_comp (R := R) (k := k) (K := K)) rfl

@[reassoc (attr := simp)]
theorem residueExtensionGeometricIso_hom_over :
    (residueExtensionGeometricIso (k := k) (K := K) f).hom ≫ cₗ[R,K,f] =
      pullback.snd (cₗ[R,k,f]) g := by
  simp [residueExtensionGeometricIso]

@[reassoc (attr := simp)]
private theorem residueExtensionGeometricIso_hom_model :
    (residueExtensionGeometricIso (k := k) (K := K) f).hom ≫ pullback.snd (dₗ[R,K]) f =
      pullback.fst (cₗ[R,k,f]) g ≫ pullback.snd (dₗ[R,k]) f := by
  simp [residueExtensionGeometricIso]

private theorem residueBase_prime_comp :
    Spec.algebraMap κ k ≫ dₗ[R,κ] = dₗ[R,k] := by
  change Spec.algebraMap κ k ≫ (Spec.algebraMap κ κ ≫ Spec.algebraMap R κ) = _
  simp [SectionFive.residueExtensionBase, Spec.algebraMap]

/-- The projection from the extended residue fibre to the prime residue fibre. -/
def residueExtensionProjection : pullback (dₗ[R,k]) f ⟶ pullback (dₗ[R,κ]) f :=
  pullback.lift (cₗ[R,k,f] ≫ Spec.algebraMap κ k) (pullback.snd (dₗ[R,k]) f) (by
    simp only [Category.assoc, residueBase_prime_comp]
    exact pullback.condition)

private def residueExtensionPrimeGeometricIso :
    pullback (cₗ[R,k,f]) g ≅ pullback (cₗ[R,κ,f]) gprime :=
  residueExtensionGeometricIso (k := k) (K := K) f ≪≫
    (residueExtensionGeometricIso (k := κ) (K := K) f).symm

@[reassoc]
private theorem residueExtensionPrimeGeometricIso_hom_over :
    (residueExtensionPrimeGeometricIso (k := k) (K := K) f).hom ≫
      pullback.snd (cₗ[R,κ,f]) gprime = pullback.snd (cₗ[R,k,f]) g := by
  simp only [residueExtensionPrimeGeometricIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← residueExtensionGeometricIso_hom_over (k := κ) (K := K) f, Iso.inv_hom_id_assoc]
  simp

private theorem residueExtensionPrimeGeometricIso_hom_fst :
    (residueExtensionPrimeGeometricIso (k := k) (K := K) f).hom ≫
      pullback.fst (cₗ[R,κ,f]) gprime =
    pullback.fst (cₗ[R,k,f]) g ≫ residueExtensionProjection (k := k) f := by
  apply pullback.hom_ext
  · simp only [Category.assoc, residueExtensionProjection, pullback.lift_fst]
    rw [pullback.condition, residueExtensionPrimeGeometricIso_hom_over_assoc,
      pullback.condition_assoc]
    congr 1
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq κ k K]
  · simp only [Category.assoc, residueExtensionProjection, pullback.lift_snd,
      residueExtensionPrimeGeometricIso, Iso.trans_hom, Iso.symm_hom]
    rw [← residueExtensionGeometricIso_hom_model (k := κ) (K := K) f, Iso.inv_hom_id_assoc]
    simp

/-- Transport the agreement data on the geometric prime residue fibre to the geometric
degree-`e` residue fibre of the same model. -/
theorem exists_agreement_on_residueExtension
    (p : ℕ) [Fact p.Prime] [CharP κ p] [CharP k p] [CharP K p]
    (e : ℕ) (he : Nat.card k = p ^ e) (hp : Nat.card κ = p)
    {ι : Type*} (S : Finset ι) (x : ι → (Spec (.of K) ⟶ pullback (cₗ[R,κ,f]) gprime))
    (hx : ∀ l, x l ≫ pullback.snd (cₗ[R,κ,f]) gprime = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t →
      x l (IsLocalRing.closedPoint K) ≠ x t (IsLocalRing.closedPoint K))
    (τ : pullback (cₗ[R,κ,f]) gprime ⟶ pullback (cₗ[R,κ,f]) gprime) [IsIso τ]
    (hτ : τ ≫ pullback.snd (cₗ[R,κ,f]) gprime = pullback.snd (cₗ[R,κ,f]) gprime)
    (hAgree : ∀ l ∈ S, x l ≫ τ =
      x l ≫ SectionFive.primeGeometricFrobeniusIterate (cₗ[R,κ,f]) gprime hp e) :
    ∃ (y : ι → (Spec (.of K) ⟶ pullback (cₗ[R,k,f]) g))
      (τq : pullback (cₗ[R,k,f]) g ⟶ pullback (cₗ[R,k,f]) g), IsIso τq ∧
      (∀ l, y l ≫ pullback.snd (cₗ[R,k,f]) g = 𝟙 _) ∧
      (∀ l ∈ S, ∀ t ∈ S, l ≠ t →
        y l (IsLocalRing.closedPoint K) ≠ y t (IsLocalRing.closedPoint K)) ∧
      τq ≫ pullback.snd (cₗ[R,k,f]) g = pullback.snd (cₗ[R,k,f]) g ∧
      (∀ l ∈ S, y l ≫ τq = y l ≫ baseChangedFrobenius g e he (cₗ[R,k,f])) :=
  SectionFive.exists_transported_prime_agreement (cₗ[R,k,f]) p e he (cₗ[R,κ,f]) gprime hp
    (residueExtensionProjection (k := k) f) (residueExtensionPrimeGeometricIso f)
    (residueExtensionPrimeGeometricIso_hom_fst f)
    (residueExtensionPrimeGeometricIso_hom_over f)
    S x hx hDistinct τ hτ hAgree

#print axioms residueExtensionGeometricIso_hom_over
#print axioms exists_agreement_on_residueExtension

end
end Theorem11
