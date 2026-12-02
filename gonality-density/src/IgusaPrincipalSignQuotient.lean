import IgusaAuxiliaryQuotientCurve
/-! # The unquotiented full curve as the quotient by its diagonal sign -/
open AlgebraicGeometry CategoryTheory TauCeti IgusaGonality IgusaMarkedTower
open scoped MatrixGroups IntermediateField
namespace IgusaAuxiliaryCurve
noncomputable section

abbrev signs (p e N : ℕ) := Subgroup.zpowers (diagonalSign p e N)

theorem signs_index {p e N : ℕ} [Fact p.Prime] (hN : 3 ≤ N) :
    (signs p e N).index = (p^e).totient * principalIndex N := by
  have hs : orderOf (diagonalSign p e N) = 2 := by
    apply orderOf_eq_prime _ (diagonalSign_ne_one hN)
    ext <;> simp [diagonalSign, sq]
  have hc : Nat.card (signs p e N) = 2 := (Nat.card_zpowers _).trans hs
  have h := (signs p e N).card_mul_index
  rw [hc, card_igusa_level_group (Fact.out : p.Prime) hN] at h
  omega

variable {K : Type} [Field K] [IsAlgClosed K] {p N : ℕ}
    [Fact p.Prime] [CharP K p] [NeZero N] (T : Mark K p N)

private def signFixedEquiv {L G : Type} [Field L] [Algebra K L] [Group G]
    (ρ : G →* (L ≃ₐ[K] L)) (a : G) (ha : ρ a = 1) (J : Subgroup G) (hJ : J = Subgroup.zpowers a) :
    IntermediateField.fixedField (J.map ρ) ≃ₐ[K] L := by
  subst J
  apply (IntermediateField.equivOfEq _).trans IntermediateField.topEquiv
  rw [MonoidHom.map_zpowers, ha, Subgroup.zpowers_one_eq_bot, IntermediateField.fixedField_bot]

/-- At exponent zero the sign quotient has exactly the function field of
the original marked tame component. -/
def signTameFunctionField :
    (quotientCurve T (dvd_refl N) 0 (signs p 0 N)).toScheme.functionField ≃ₐ[K] T.base.functionField := by
  apply (quotientCurveFunctionField T (dvd_refl N) 0 _).trans
  exact signFixedEquiv _ _ (T.tameFieldAction_sign _) _ (by rw [tameReduction_refl, Subgroup.comap_id])

/-- The positive-level sign quotient has the function field of the full primitive cover. -/
def signPositiveFunctionField (n : ℕ) :
    (quotientCurve T (dvd_refl N) (n+1) (signs p (n+1) N)).toScheme.functionField ≃ₐ[K]
      (T.positive n).functionField := by
  apply (quotientCurveFunctionField T (dvd_refl N) (n+1) _).trans
  exact signFixedEquiv _ _ (T.jointFieldAction_sign _ _) _ (by rw [tameReduction_refl, Subgroup.comap_id])

#print axioms signs_index
#print axioms signTameFunctionField
#print axioms signPositiveFunctionField
end
end IgusaAuxiliaryCurve
