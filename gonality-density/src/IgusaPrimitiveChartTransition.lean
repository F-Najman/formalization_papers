import IgusaPrimitiveChart
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Inertia

/-!
# Successive primitive Igusa charts

Substitution by the next Verschiebung gives the ring map for the forgetful morphism.
The Eisenstein charts at both levels then give its rank and ramification index.
-/

open IsLocalRing
open scoped PowerSeries

namespace IgusaPrimitiveChart

noncomputable section

section Algebra

variable {A : Type*} [CommRing A] (V : ℕ → A⟦X⟧)
  (hV : ∀ i, PowerSeries.constantCoeff (V i) = 0)

include hV in
/-- The upper primitive equation is the pullback of the lower one by Verschiebung. -/
theorem primitive_succ (r : ℕ) :
    (primitive V r).subst (V (r + 1)) = primitive V (r + 1) := by
  rw [primitive, PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_tail V hV r))
    (PowerSeries.HasSubst.of_constantCoeff_zero' (hV (r + 1)))]
  rfl

/-- Pullback along the forgetful morphism on primitive generator coordinates. -/
def transition (r : ℕ) : ChartRing (primitive V r) →ₐ[A] ChartRing (primitive V (r + 1)) :=
  Ideal.quotientMapₐ _
    (PowerSeries.substAlgHom (R := A) (PowerSeries.HasSubst.of_constantCoeff_zero' (hV (r + 1))))
    (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      rw [PowerSeries.coe_substAlgHom]
      rw [primitive_succ V hV r]
      exact Ideal.mem_span_singleton_self _)

/-- The lower coordinate pulls back to the next Verschiebung evaluated at the upper coordinate. -/
theorem transition_coordinate (r : ℕ) :
    transition V hV r (coordinate (primitive V r)) =
      Ideal.Quotient.mk (Ideal.span {primitive V (r + 1)}) (V (r + 1)) := by
  change (Ideal.Quotient.mk (Ideal.span {primitive V (r + 1)}))
    ((PowerSeries.substAlgHom (R := A) (PowerSeries.HasSubst.of_constantCoeff_zero'
      (hV (r + 1)))) PowerSeries.X) = _
  rw [PowerSeries.coe_substAlgHom]
  rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (hV (r + 1)))]

end Algebra

section Ramification

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [IsDomain A] [IsDomain B] [IsDomain C]
  [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] [IsDiscreteValuationRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [Module.Finite A B] [Module.Finite A C] [Module.Free A B] [Module.Free A C]

include A in
omit [Module.Finite A C] in
private theorem faithfulSMul_step : FaithfulSMul B C := by
  have := Algebra.IsIntegral.of_finite A B
  let f := algebraMap B C
  apply (faithfulSMul_iff_algebraMap_injective B C).2
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hker
  have hmax := (RingHom.ker_isPrime f).isMaximal hker
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hmem : algebraMap A B π ∈ maximalIdeal B :=
    IsLocalRing.map_maximalIdeal_le (algebraMap A B) <|
      Ideal.mem_map_of_mem _ ((mem_maximalIdeal π).2 hπ.not_isUnit)
  have hz : f (algebraMap A B π) = 0 :=
    RingHom.mem_ker.mp ((IsLocalRing.eq_maximalIdeal hmax).symm ▸ hmem)
  apply hπ.ne_zero
  apply FaithfulSMul.algebraMap_injective A C
  simpa only [map_zero, IsScalarTower.algebraMap_apply A B C] using hz

include A in
/-- In a tower of finite free DVR extensions, if the outer and lower ramification indices
are the corresponding ranks and the residual degrees are one, the same is true of the
upper step. -/
private theorem step_invariants {d p : ℕ} (hd : 0 < d)
    (hB : Module.finrank A B = d) (hC : Module.finrank A C = d * p)
    (heB : (maximalIdeal B).ramificationIdx A = d)
    (heC : (maximalIdeal C).ramificationIdx A = d * p)
    (hfB : (maximalIdeal B).inertiaDeg A = 1)
    (hfC : (maximalIdeal C).inertiaDeg A = 1) :
    Module.finrank B C = p ∧ (maximalIdeal C).ramificationIdx B = p ∧
      (maximalIdeal C).inertiaDeg B = 1 := by
  have := faithfulSMul_step (A := A) (B := B) (C := C)
  have : Module.Finite B C := Module.Finite.of_restrictScalars_finite A B C
  have := Algebra.IsIntegral.of_finite B C
  have : (maximalIdeal C).LiesOver (maximalIdeal B) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap B C)).symm⟩
  have hrank := Module.finrank_mul_finrank A B C
  have he := Ideal.ramificationIdx_tower (R := A) (maximalIdeal B) (maximalIdeal C)
  have hf := Ideal.inertiaDeg_tower (R := A) (maximalIdeal B) (maximalIdeal C)
  rw [hB, hC] at hrank
  rw [heB, heC] at he
  rw [hfB, hfC, one_mul] at hf
  exact ⟨Nat.eq_of_mul_eq_mul_left hd hrank, Nat.eq_of_mul_eq_mul_left hd he.symm, hf.symm⟩

end Ramification

section PrimitiveStep

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A]

/-- Every step between positive primitive levels is a finite extension of rank `p`,
with ramification index `p` and inertia degree one. -/
theorem transition_invariants (V : ℕ → A⟦X⟧) (hV : ∀ i, PowerSeries.constantCoeff (V i) = 0)
    (p : ℕ) (hp : 1 < p) (hres : ∀ i, ((V i).map (residue A)).order = (p : ℕ∞))
    (hHasse : Irreducible (PowerSeries.coeff 1 (V 0))) (r : ℕ) :
    let B := ChartRing (primitive V r)
    let C := ChartRing (primitive V (r + 1))
    let : Algebra B C := (transition V hV r).toRingHom.toAlgebra
    Module.finrank B C = p ∧ ∀ (q : Ideal C), q.IsMaximal →
      q.ramificationIdx B = p ∧ q.inertiaDeg B = 1 := by
  let B := ChartRing (primitive V r)
  let C := ChartRing (primitive V (r + 1))
  let : Algebra B C := (transition V hV r).toRingHom.toAlgebra
  have : IsScalarTower A B C :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := C)
      (fun a ↦ ((transition V hV r).commutes a).symm)
  have hB := primitive_chart V hV p hp hres hHasse r
  have hC := primitive_chart V hV p hp hres hHasse (r + 1)
  have : IsDomain B := hB.domain
  have : IsDomain C := hC.domain
  have : IsDiscreteValuationRing B := hB.dvr
  have : IsDiscreteValuationRing C := hC.dvr
  have : Module.Finite A B := hB.finite
  have : Module.Finite A C := hC.finite
  have : Module.Free A B := hB.free
  have : Module.Free A C := hC.free
  have hd : 0 < (p - 1) * p ^ r :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp) (pow_pos (by omega) r)
  obtain ⟨heB, hfB⟩ := hB.ramification _ (maximalIdeal.isMaximal B)
  obtain ⟨heC, hfC⟩ := hC.ramification _ (maximalIdeal.isMaximal C)
  simp only [pow_succ, ← Nat.mul_assoc] at heC
  have hCrank : Module.finrank A C = (p - 1) * p ^ r * p := by
    rw [hC.rank_eq, pow_succ, Nat.mul_assoc]
  obtain ⟨hrank, he, hf⟩ := step_invariants (A := A) hd hB.rank_eq hCrank heB heC hfB hfC
  refine ⟨hrank, fun q hq ↦ ?_⟩
  rw [IsLocalRing.eq_maximalIdeal hq]
  exact ⟨he, hf⟩

end PrimitiveStep

end
end IgusaPrimitiveChart
