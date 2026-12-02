import IgusaChartDifferentDerivative
import IgusaChartDifferentMonogenic

/-!
# The wild different between successive primitive Igusa charts
-/

open TauCeti IsLocalRing
open scoped PowerSeries

namespace IgusaPrimitiveChart

noncomputable section

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] (F : FormalGroup A) [F.IsComm]
  (p : ℕ) [Fact p.Prime] [CharP A p] [CharP (ResidueField A) p]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The different of the wild step from level r+1 to level r+2 is the maximal ideal
of the upper chart to the power given by the upper ramification index times the
Hasse multiplicity of the twisted Verschiebung. -/
theorem differentIdeal_transition
    (hF : (F.map (residue A)).height p = 2)
    (hπ : Irreducible (PowerSeries.coeff 1 (verschiebungSeries F p 0))) (r : ℕ) :
    let V := verschiebungSeries F p
    let hV := constantCoeff_verschiebungSeries F p
    let H : ∀ i, Chart (primitive V i) ((p - 1) * p ^ i) :=
      primitive_chart V hV p (Fact.out : p.Prime).one_lt (residue_order_verschiebungSeries F p hF) hπ
    let B := ChartRing (primitive V r)
    let C := ChartRing (primitive V (r + 1))
    let _ : IsDomain B := (H r).domain
    let _ : IsDomain C := (H (r + 1)).domain
    let _ : IsDiscreteValuationRing B := (H r).dvr
    let _ : IsDiscreteValuationRing C := (H (r + 1)).dvr
    let _ : Module.Finite A B := (H r).finite
    let _ : Module.Free A C := (H (r + 1)).free
    let _ : FaithfulSMul A C := Module.Free.instFaithfulSMulOfNontrivial A C
    let _ : Algebra B C := (transition V hV r).toRingHom.toAlgebra
    let _ : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq
      (fun a ↦ ((transition V hV r).commutes a).symm)
    let _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
    let _ : FaithfulSMul B C := Algebra.IsAlgebraic.faithfulSMul_tower_top A B C
    differentIdeal B C = maximalIdeal C ^ ((p - 1) * p ^ (r + 1) * p ^ (r + 1)) := by
  dsimp only
  let V := verschiebungSeries F p
  let hV := constantCoeff_verschiebungSeries F p
  let H : ∀ i, Chart (primitive V i) ((p - 1) * p ^ i) :=
    primitive_chart V hV p (Fact.out : p.Prime).one_lt (residue_order_verschiebungSeries F p hF) hπ
  let B := ChartRing (primitive V r)
  let C := ChartRing (primitive V (r + 1))
  let _ : IsDomain B := (H r).domain
  let _ : IsDomain C := (H (r + 1)).domain
  let _ : IsDiscreteValuationRing B := (H r).dvr
  let _ : IsDiscreteValuationRing C := (H (r + 1)).dvr
  let _ : Module.Finite A B := (H r).finite
  let _ : Module.Finite A C := (H (r + 1)).finite
  let _ : Module.Free A B := (H r).free
  let _ : Module.Free A C := (H (r + 1)).free
  let _ : FaithfulSMul A B := Module.Free.instFaithfulSMulOfNontrivial A B
  let _ : FaithfulSMul A C := Module.Free.instFaithfulSMulOfNontrivial A C
  let _ : Algebra B C := (transition V hV r).toRingHom.toAlgebra
  let _ : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq
    (fun a ↦ ((transition V hV r).commutes a).symm)
  let _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let _ : FaithfulSMul B C := Algebra.IsAlgebraic.faithfulSMul_tower_top A B C
  let _ : Module.Finite B C := Module.Finite.of_restrictScalars_finite A B C
  let d (i : ℕ) := (p - 1) * p ^ i
  have horder (i : ℕ) : ((primitive V i).map (residue A)).order = (d i : ℕ∞) :=
    residue_order_primitive V hV p (Fact.out : p.Prime).pos
      (residue_order_verschiebungSeries F p hF) i
  have hconst (i : ℕ) : Irreducible (PowerSeries.constantCoeff (primitive V i)) := by
    rwa [constantCoeff_primitive V hV i]
  have hpos (i : ℕ) : 0 < d i := Nat.mul_pos
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) (pow_pos (Fact.out : p.Prime).pos i)
  have hcderiv (i : ℕ) : primitiveDerivative V i ≠ 0 :=
    primitiveDerivative_ne_zero F p hF hπ i
  have hdB := (chart_separable_and_different (H r) (horder r) (hconst r) (hpos r)
    (hcderiv r)).2
  obtain ⟨hsep, hdC⟩ := chart_separable_and_different (H (r + 1))
    (horder (r + 1)) (hconst (r + 1)) (hpos (r + 1)) (hcderiv (r + 1))
  let _ := hsep
  have hmul := differentIdeal_eq_differentIdeal_mul_differentIdeal A B C
  change differentIdeal A B = Ideal.span {primitiveDerivative V r} at hdB
  change differentIdeal A C = Ideal.span {primitiveDerivative V (r + 1)} at hdC
  rw [hdB, hdC, Ideal.map_span, Set.image_singleton, primitiveDerivative_succ V hV r,
    ← Ideal.span_singleton_mul_span_singleton] at hmul
  let a := algebraMap B C (primitiveDerivative V r)
  have ha : a ≠ 0 :=
    (FaithfulSMul.algebraMap_injective B C).ne (hcderiv r) |>.trans_eq (map_zero _)
  change Ideal.span {a} * Ideal.span {transitionDerivative V r} =
    differentIdeal B C * Ideal.span {a} at hmul
  have heq : differentIdeal B C = Ideal.span {transitionDerivative V r} := by
    apply (Ideal.span_singleton_mul_right_inj ha).mp
    exact (mul_comm _ _).trans hmul.symm
  exact heq.trans (transitionDerivative_span_eq_pow F p hF hπ r)

#print axioms differentIdeal_transition

end
end IgusaPrimitiveChart
