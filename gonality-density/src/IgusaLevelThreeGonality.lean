import IgusaHesseComponent
import IgusaSectionSevenBounds
import IgusaComponentGonality

/-! # The rational tame component at level three and the binary Igusa tower -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Polynomial
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaMarkedTower
open scoped IntermediateField
namespace IgusaLevelThreeGonality
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Every component of the tame level-three space has rational function field over K. -/
def rationalBase (T : Mark K p 3) : T.base.functionField ≃ₐ[K] RatFunc K := by
  let q : K[X] := X^3-1
  let A := IgusaHesseComponent.ParameterRing K
  have hn : q ≠ 0 := by simpa [q] using X_pow_sub_C_ne_zero (R := K) (n := 3) (by decide) 1
  have hu : IsUnit (algebraMap K[X] (RatFunc K) q) :=
    isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne_iff.mpr hn)
  let l : A →+* RatFunc K := IsLocalization.Away.lift q hu
  let _ : Algebra A (RatFunc K) := l.toAlgebra
  let _ : IsScalarTower K[X] A (RatFunc K) := IsScalarTower.of_algebraMap_eq'
    (IsLocalization.Away.lift_comp q hu).symm
  let _ : IsScalarTower K A (RatFunc K) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply K K[X] A, ← IsScalarTower.algebraMap_apply K[X] A (RatFunc K),
      ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
  let _ : IsFractionRing A (RatFunc K) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers q) A (RatFunc K)
  let e := IgusaHesseComponent.componentOverIsoParameterLine T.tame T.point
  let j : Spec (.of A) ⟶ T.base := ((Over.forget _).mapIso e).inv
  let _ : IsIso j := inferInstanceAs (IsIso (((Over.forget _).mapIso e).inv))
  exact j.functionFieldAlgEquivOfIsOpenImmersion (k := K) (Over.w e.inv) (RatFunc K)

omit [Fact p.Prime] [CharP K p] in
theorem gonality_base (T : Mark K p 3) : gonality K T.base.functionField = 1 :=
  (rationalBase T).gonality_eq.trans gonality_ratFunc

/-- At p = 2 and tame level three, pullback from the rational base attains the single-place
lower bound. The gonality at every positive level is exactly its covering degree. -/
theorem binary_gonality [CharP K 2] (T : Mark K 2 3) (n : ℕ) :
    gonality K (T.positive n).functionField = 2^n := by
  apply Nat.le_antisymm
  · have H := T.gonality_upper n
    simpa [gonality_base T, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos n)] using H
  exact IgusaComponentDegreeBound.marked_gonality K 3 T.tame T.fine 2 T.model.equation T.model.supersingular T.marking n

end
end IgusaLevelThreeGonality
