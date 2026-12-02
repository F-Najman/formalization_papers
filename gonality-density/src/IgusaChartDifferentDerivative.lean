import IgusaPrimitiveChartFormalGroup
import IgusaPrimitiveChartTransition
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing

/-!
# Derivatives of the primitive Igusa chart equations
-/

open TauCeti IsLocalRing PowerSeries
open scoped PowerSeries

namespace IgusaPrimitiveChart

noncomputable section

/-- The derivative of an isogeny of formal groups generates the ideal of its tangent
coefficient. The two invariant differentials are units. -/
theorem derivative_span_formalGroupHom
    {A : Type*} [CommRing A] {F G : FormalGroup A} (f : FormalGroupHom F G) :
    Ideal.span {PowerSeries.derivative f.toPowerSeries} =
      Ideal.span {PowerSeries.C (PowerSeries.coeff 1 f.toPowerSeries)} := by
  have hleft : IsUnit (G.invariantDifferential.subst f.toPowerSeries) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' f.zero_constantCoeff,
      Algebra.algebraMap_self_apply, G.constantCoeff_invariantDifferential]
    exact isUnit_one
  have hright : IsUnit F.invariantDifferential :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (F.constantCoeff_invariantDifferential ▸ isUnit_one)
  have heq := f.subst_invariantDifferential_mul_derivative
  rw [PowerSeries.smul_eq_C_mul] at heq
  have hi := congrArg (fun z : A⟦X⟧ ↦ Ideal.span {z}) heq
  rwa [Ideal.span_singleton_mul_left_unit hleft,
    Ideal.span_singleton_mul_right_unit hright] at hi

variable {A : Type*} [CommRing A] (F : FormalGroup A) [F.IsComm]
  (p : ℕ) [Fact p.Prime] [CharP A p]

/-- At twist i the differential of Verschiebung generates the corresponding
Frobenius power of the first Hasse ideal. -/
theorem derivative_span_verschiebungSeries (i : ℕ) :
    Ideal.span {PowerSeries.derivative (verschiebungSeries F p i)} =
      Ideal.span {PowerSeries.C ((PowerSeries.coeff 1 (verschiebungSeries F p 0)) ^ (p ^ i))} := by
  have ht : PowerSeries.coeff 1 (verschiebungSeries F p i) =
      (PowerSeries.coeff 1 (verschiebungSeries F p 0)) ^ (p ^ i) := by
    rw [verschiebungSeries, PowerSeries.coeff_map, iterateFrobenius_def,
      verschiebungSeries, PowerSeries.coeff_map, iterateFrobenius_def, pow_zero, pow_one]
  rw [← ht, verschiebungSeries_eq_formalVerschiebung F p i]
  exact derivative_span_formalGroupHom _

section Transition

variable {A : Type*} [CommRing A] (V : ℕ → A⟦X⟧)
  (hV : ∀ i, PowerSeries.constantCoeff (V i) = 0)

/-- Quotient evaluation of the derivative of the defining primitive equation. -/
def primitiveDerivative (r : ℕ) : ChartRing (primitive V r) :=
  Ideal.Quotient.mk _ (PowerSeries.derivative (primitive V r))

/-- Quotient evaluation of the derivative of the forgetful power series. -/
def transitionDerivative (r : ℕ) : ChartRing (primitive V (r + 1)) :=
  Ideal.Quotient.mk _ (PowerSeries.derivative (V (r + 1)))

include hV in
/-- The two primitive derivatives and the Verschiebung derivative obey the chain
rule on the chart rings. -/
theorem primitiveDerivative_succ (r : ℕ) :
    primitiveDerivative V (r + 1) =
      transition V hV r (primitiveDerivative V r) * transitionDerivative V r := by
  unfold primitiveDerivative transitionDerivative
  have h := congrArg PowerSeries.derivative (primitive_succ V hV r).symm
  rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' (hV (r + 1)))] at h
  rw [h, map_mul]
  congr 1
  simp [transition, PowerSeries.coe_substAlgHom]

include hV in
/-- At the first primitive level, the product of the coordinate and primitive
derivative is the derivative of the first Verschiebung. -/
theorem coordinate_mul_primitiveDerivative_zero :
    coordinate (primitive V 0) * primitiveDerivative V 0 =
      Ideal.Quotient.mk (Ideal.span {primitive V 0}) (PowerSeries.derivative (V 0)) := by
  have heq : PowerSeries.X * primitive V 0 = V 0 := by
    simpa [tail] using (kernel_eq_tail_mul_primitive V hV 0).symm
  have hd := congrArg PowerSeries.derivative heq
  rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one] at hd
  have h := congrArg (Ideal.Quotient.mk (Ideal.span {primitive V 0})) hd
  simpa only [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self (primitive V 0)), zero_add, add_zero,
    coordinate, primitiveDerivative] using h

end Transition

section SupersingularDerivative

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] (F : FormalGroup A) [F.IsComm]
  (p : ℕ) [Fact p.Prime] [CharP A p] [CharP (ResidueField A) p]

/-- On the chart at upper level, the forgetful differential generates the power
of the maximal ideal obtained by multiplying the Hasse order by the ramification index. -/
theorem transitionDerivative_span_eq_pow
    (hF : (F.map (residue A)).height p = 2)
    (hπ : Irreducible (PowerSeries.coeff 1 (verschiebungSeries F p 0))) (r : ℕ) :
    let V := verschiebungSeries F p
    let B := ChartRing (primitive V (r + 1))
    let _ := (primitive_chart V (constantCoeff_verschiebungSeries F p) p
      (Fact.out : p.Prime).one_lt (residue_order_verschiebungSeries F p hF) hπ (r + 1)).dvr
    Ideal.span {transitionDerivative V r} = maximalIdeal B ^ ((p - 1) * p ^ (r + 1) * p ^ (r + 1)) := by
  let V := verschiebungSeries F p
  let B := ChartRing (primitive V (r + 1))
  let π := PowerSeries.coeff 1 (V 0)
  let H := primitive_chart V (constantCoeff_verschiebungSeries F p) p
    (Fact.out : p.Prime).one_lt (residue_order_verschiebungSeries F p hF) hπ (r + 1)
  let _ : IsDomain B := H.domain
  let _ : IsDiscreteValuationRing B := H.dvr
  let _ : Module.Finite A B := H.finite
  let _ : Module.Free A B := H.free
  let _ : Nontrivial B := H.domain.toNontrivial
  have inj := FaithfulSMul.algebraMap_injective A B
  have hintegral : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hi := congrArg (Ideal.map (Ideal.Quotient.mk (Ideal.span {primitive V (r + 1)})))
    (derivative_span_verschiebungSeries F p (r + 1))
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hi
  change Ideal.span {transitionDerivative V r} =
    Ideal.span {algebraMap A B (π ^ (p ^ (r + 1)))} at hi
  change Ideal.span {transitionDerivative V r} =
    maximalIdeal B ^ ((p - 1) * p ^ (r + 1) * p ^ (r + 1))
  have hπmap : Ideal.span {algebraMap A B π} = (maximalIdeal A).map (algebraMap A B) := by
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rw [hi, map_pow, ← Ideal.span_singleton_pow, hπmap]
  have hnonzero : (maximalIdeal A).map (algebraMap A B) ≠ ⊥ := by
    intro hz
    have hz' : Ideal.span {algebraMap A B π} = ⊥ := hπmap.trans hz
    apply hπ.ne_zero
    exact inj ((Ideal.span_singleton_eq_bot.mp hz').trans (map_zero _).symm)
  rw [TauCeti.IsDiscreteValuationRing.map_maximalIdeal_eq_pow_ramificationIdx hnonzero,
    (H.ramification _ (maximalIdeal.isMaximal B)).1]
  exact (pow_mul (maximalIdeal B) ((p - 1) * p ^ (r + 1)) (p ^ (r + 1))).symm

/-- The nonzero Hasse parameter forces the derivative of every primitive equation to
be nonzero in its own chart ring. -/
theorem primitiveDerivative_ne_zero
    (hF : (F.map (residue A)).height p = 2)
    (hπ : Irreducible (PowerSeries.coeff 1 (verschiebungSeries F p 0))) (r : ℕ) :
    primitiveDerivative (verschiebungSeries F p) r ≠ 0 := by
  let V := verschiebungSeries F p
  let hV := constantCoeff_verschiebungSeries F p
  let H : ∀ i : ℕ, Chart (primitive V i) ((p - 1) * p ^ i) :=
    primitive_chart V hV p (Fact.out : p.Prime).one_lt (residue_order_verschiebungSeries F p hF) hπ
  change primitiveDerivative V r ≠ 0
  induction r with
  | zero =>
    let B := ChartRing (primitive V 0)
    let _ : IsDomain B := (H 0).domain
    let _ : Nontrivial B := (H 0).domain.toNontrivial
    let _ : Module.Free A B := (H 0).free
    intro hz
    have hz' := coordinate_mul_primitiveDerivative_zero V hV
    rw [hz, mul_zero] at hz'
    have hi := congrArg (Ideal.map (Ideal.Quotient.mk (Ideal.span {primitive V 0})))
      (derivative_span_verschiebungSeries F p 0)
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, ← hz',
      pow_zero, pow_one, Ideal.span_singleton_eq_bot.mpr rfl, eq_comm,
      Ideal.span_singleton_eq_bot] at hi
    have hi' : algebraMap A B (PowerSeries.coeff 1 (V 0)) = 0 := hi
    exact hπ.ne_zero ((FaithfulSMul.algebraMap_injective A B) (hi'.trans (map_zero _).symm))
  | succ r ih =>
    let B := ChartRing (primitive V r)
    let C := ChartRing (primitive V (r + 1))
    let _ : IsDomain B := (H r).domain
    let _ : IsDomain C := (H (r + 1)).domain
    let _ : Nontrivial C := (H (r + 1)).domain.toNontrivial
    let _ : Module.Finite A B := (H r).finite
    let _ : Module.Free A C := (H (r + 1)).free
    let _ : Algebra B C := (transition V hV r).toRingHom.toAlgebra
    let _ : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq
      (fun a ↦ ((transition V hV r).commutes a).symm)
    let _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
    have hinj := Algebra.IsAlgebraic.injective_tower_top B (FaithfulSMul.algebraMap_injective A C)
    rw [primitiveDerivative_succ V hV r]
    apply mul_ne_zero (show algebraMap B C (primitiveDerivative V r) ≠ 0 from
      (hinj.ne ih).trans_eq (map_zero _))
    intro hz
    have hi := congrArg (Ideal.map (Ideal.Quotient.mk (Ideal.span {primitive V (r + 1)})))
      (derivative_span_verschiebungSeries F p (r + 1))
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hi
    change Ideal.span {transitionDerivative V r} =
      Ideal.span {algebraMap A C ((PowerSeries.coeff 1 (V 0)) ^ (p ^ (r + 1)))} at hi
    rw [hz, Ideal.span_singleton_eq_bot.mpr rfl, eq_comm, Ideal.span_singleton_eq_bot] at hi
    exact pow_ne_zero _ hπ.ne_zero ((FaithfulSMul.algebraMap_injective A C)
      (hi.trans (map_zero _).symm))

end SupersingularDerivative

end
end IgusaPrimitiveChart
