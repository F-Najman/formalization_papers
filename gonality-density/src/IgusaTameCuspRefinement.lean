import IgusaAllTameCuspWidths
import TauCeti.FieldTheory.FunctionField.Different.Tame

/-! # Tame ramification indices above the cusps under refinement of full level -/
open TauCeti IgusaMarkedTower IgusaGonality IgusaAuxiliaryDescent IgusaAuxiliaryModuli
open IgusaModularDegree
open scoped IntermediateField

namespace IgusaAllTame
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ} [NeZero N] [NeZero M]
    [Fact p.Prime] [CharP K p] (T : Mark K p M) (hNM : N ∣ M) (hN : (N : K) ≠ 0) (h3 : 3 ≤ N)

local notation "U" => reduceMark T hNM hN h3
local notation "f" => tamePullback T hNM hN h3

private local instance finiteRelative : FiniteDimensional (f).fieldRange T.base.functionField := by
  rw [tamePullback_fieldRange]
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let A := (tameReduction p 0 hNM).ker.map ρ
  let : Finite A := Finite.of_surjective _ (ρ.subgroupMap_surjective _)
  exact inferInstanceAs (FiniteDimensional (FixedPoints.subfield A T.base.functionField) T.base.functionField)

private local instance integralRelative : Algebra.IsIntegral (f).fieldRange T.base.functionField :=
  @Algebra.IsIntegral.of_finite _ _ _ _ _ (finiteRelative T hNM hN h3)

/-- At each place over j = ∞, the ramification index of the actual fine-level refinement
from M down to N is the quotient of the two tame levels. -/
theorem refinement_ramificationIdx_at_j_pole (P : Place K T.base.functionField)
    (hP : P.ord (tameJ T) < 0) : Place.ramificationIdx (f).fieldRange P = M / N := by
  let a := AlgEquiv.ofInjectiveField (f)
  let Q := (P.restrict K (f).fieldRange).map a.symm
  have he := Place.ord_algebraMap_restrict K (f).fieldRange P (a (tameJ (U)))
  have hj : algebraMap (f).fieldRange T.base.functionField (a (tameJ (U))) = tameJ T :=
    tamePullback_j T hNM hN h3
  have hQ : Q.ord (tameJ (U)) = (P.restrict K (f).fieldRange).ord (a (tameJ (U))) := by
    exact Place.ord_map ..
  rw [hj, ← hQ] at he
  have hepos : 0 < (Place.ramificationIdx (f).fieldRange P : ℤ) := by
    exact_mod_cast Place.ramificationIdx_pos (f).fieldRange P
  have hneg : Q.ord (tameJ (U)) < 0 := by
    by_contra! h
    exact hP.not_ge (he ▸ mul_nonneg hepos.le h)
  rw [(tameJ_cusp_count_and_width T).2 P hP, (tameJ_cusp_count_and_width (U)).2 Q hneg,
    mul_neg,neg_inj] at he
  have hx : M = Place.ramificationIdx (f).fieldRange P * N := by exact_mod_cast he
  exact ((congrArg (· / N) hx).trans (Nat.mul_div_cancel _ (NeZero.pos _))).symm

private local instance separableRelative : Algebra.IsSeparable (f).fieldRange T.base.functionField := by
  rw [tamePullback_fieldRange]
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let A := (tameReduction p 0 hNM).ker.map ρ
  let : Finite A := Finite.of_surjective _ (ρ.subgroupMap_surjective _)
  have hg : IsGalois (FixedPoints.subfield A T.base.functionField) T.base.functionField := inferInstance
  exact hg.to_isSeparable

/-- On a cusp the refinement is tame and its different exponent is M/N − 1. -/
theorem refinement_differentExponent_at_j_pole (P : Place K T.base.functionField)
    (hP : P.ord (tameJ T) < 0) : Place.differentExponent K (f).fieldRange P + 1 = M / N := by
  have he := refinement_ramificationIdx_at_j_pole T hNM hN h3 P hP
  have hbase : IsFunctionField K (f).fieldRange := T.base_oneVariable.of_isAlgebraic_top
  have ht := (Place.isTame_iff_not_dvd_ramificationIdx K (f).fieldRange P hbase p).mpr (by
    rw [he]
    intro hp
    exact (not_congr (CharP.cast_eq_zero_iff K p M)).mp T.tame (hp.trans (Nat.div_dvd_of_dvd hNM)))
  exact ((Place.ramificationIdx_eq_differentExponent_add_one_iff K (f).fieldRange P).mpr ht).symm.trans he

/-- Total contribution of the actual j-poles to the degree of the different of
a fine level refinement. Each residue field at these geometric places has degree one. -/
theorem sum_cusp_different :
    ∑ P ∈ (Place.finite_setOf_ord_neg T.base_oneVariable (tameJ T)).toFinset,
      Place.differentExponent K (f).fieldRange P * P.degree =
        (principalIndex M / M) * (M / N - 1) := by
  classical
  let S := (Place.finite_setOf_ord_neg T.base_oneVariable (tameJ T)).toFinset
  have hS (P : Place K T.base.functionField) : P ∈ S ↔ P.ord (tameJ T) < 0 :=
    Set.Finite.mem_toFinset _
  change (∑ P ∈ S, _) = _
  have hc : S.card = principalIndex M / M := by
    have hset : (↑S : Set (Place K T.base.functionField)) = {P | P.ord (tameJ T) < 0} := Set.ext hS
    rw [← Set.ncard_coe_finset, hset, (tameJ_cusp_count_and_width T).1]
  calc
    _ = ∑ _ ∈ S, (M / N - 1) := Finset.sum_congr rfl (fun P hP => by
      have hd := refinement_differentExponent_at_j_pole T hNM hN h3 P ((hS P).mp hP)
      rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField T.base_oneVariable,mul_one]
      omega)
    _ = _ := by simp [hc]

#print axioms sum_cusp_different
#print axioms refinement_differentExponent_at_j_pole
#print axioms refinement_ramificationIdx_at_j_pole
end
end IgusaAllTame
