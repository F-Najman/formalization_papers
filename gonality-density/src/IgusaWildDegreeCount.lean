import IgusaWildDegreeBound
import IgusaPrincipalMassEichler
import TauCeti.AlgebraicGeometry.Scheme.Place.Injective

/-! # Summing the local estimates over distinct centers on one curve -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField
namespace IgusaWildDegreeBound
noncomputable section
universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {F : Type u} [Field F] [Algebra K F]
  {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of K))] [X.IsSeparated]
  [Algebra F X.functionField] [IsScalarTower K F X.functionField]
  [FiniteDimensional F X.functionField] [IsGalois F X.functionField]

/-- On one separated integral curve, different marked centers determine different places.
Consequently all the local contributions can be counted without choosing place embeddings. -/
theorem bound_of_centers {ι : Type*} (c : ι → X) (hi : Function.Injective c)
    [∀ i, IsDiscreteValuationRing (X.presheaf.stalk (c i))]
    (hF : IsFunctionField K F) (hX : IsFunctionField K X.functionField)
    (p n : ℕ) (hp : p.Prime) (hrank : Module.finrank F X.functionField = p)
    (hw : ∀ i, (X.toPlace (k := K) (c i)).IsTotallyRamified F ∧
      (p-1)*p^(2*(n+1)) ≤ (X.toPlace (k := K) (c i)).differentExponent K F)
    {z : X.functionField} (ht : Transcendental K z) (hz : z ∉ Set.range (algebraMap F X.functionField)) :
    Nat.card ι * p^(2*(n+1)) ≤ 2 * Module.finrank K⟮z⟯ X.functionField := by
  classical
  let S := places (L := X.functionField) hF p n hp
  let m (i : ι) : S := ⟨X.toPlace (k := K) (c i), (mem_places hF p n hp _).mpr (hw i)⟩
  have hm : Function.Injective m := fun i j h => hi (toPlace_eq_iff.mp (congrArg Subtype.val h))
  have hcard : Nat.card ι ≤ S.card := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective m hm
  exact (Nat.mul_le_mul_right _ hcard).trans (degree_bound hF hX p n hp hrank ht hz)

/-- The coefficient of Lemma 7.3 from one marked center for each fixed-pairing
supersingular point on a single curve. -/
theorem bound_of_fixed_pairing_centers [DecidableEq K] (p N : ℕ) [CharP K p] [NeZero N]
    (hp : p.Prime) (hlevel : 3 ≤ N) (hN : (N : K) ≠ 0) (ζ : Additive (rootsOfUnity N K))
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
    (c : IgusaPrincipalMass.SupersingularPoints K p N hN ζ → X) (hi : Function.Injective c)
    [∀ i, IsDiscreteValuationRing (X.presheaf.stalk (c i))]
    (hF : IsFunctionField K F) (hX : IsFunctionField K X.functionField)
    (n : ℕ) (hrank : Module.finrank F X.functionField = p)
    (hw : ∀ i, (X.toPlace (k := K) (c i)).IsTotallyRamified F ∧
      (p-1)*p^(2*(n+1)) ≤ (X.toPlace (k := K) (c i)).differentExponent K F)
    {z : X.functionField} (ht : Transcendental K z) (hz : z ∉ Set.range (algebraMap F X.functionField)) :
    (p-1)*IgusaGonality.principalIndex N*p^(2*(n+1)) ≤ 24*Module.finrank K⟮z⟯ X.functionField := by
  let a := Nat.card (IgusaPrincipalMass.SupersingularPoints K p N hN ζ)
  have he := IgusaPrincipalMass.card_supersingularPoints hp hlevel hN ζ hζ
  have hh := (eq_div_iff (by decide : (12 : ℚ) ≠ 0)).mp he
  rw [← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ p from hp.one_lt.le)] at hh
  have hcard : a*12 = (p-1)*IgusaGonality.principalIndex N := by exact_mod_cast hh
  have H := bound_of_centers c hi hF hX p n hp hrank hw ht hz
  change a * _ ≤ _ at H
  rw [← hcard]
  calc
    a*12*p^(2*(n+1)) = 12*(a*p^(2*(n+1))) := by ring
    _ ≤ 12*(2*Module.finrank K⟮z⟯ X.functionField) := Nat.mul_le_mul_left 12 H
    _ = _ := by ring

end
end IgusaWildDegreeBound
