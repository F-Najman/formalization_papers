import IgusaPrimitiveChart
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.DedekindDomain.Different.Monogenic

/-!
# The different of a separable Eisenstein power series chart
-/

open TauCeti IsLocalRing Polynomial
open scoped PowerSeries Polynomial nonZeroDivisors

namespace IgusaPrimitiveChart

noncomputable section

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A]

set_option maxHeartbeats 600000 in
/-- Weierstrass preparation computes the different of the chart from the derivative of
the original power series whenever that derivative is nonzero in the chart. -/
theorem chart_separable_and_different
    {g : A⟦X⟧} {d : ℕ} (H : Chart g d)
    (horder : (g.map (residue A)).order = (d : ℕ∞))
    (hconst : Irreducible (PowerSeries.constantCoeff g)) (hd : 0 < d)
    (hne : (Ideal.Quotient.mk (Ideal.span {g})) (PowerSeries.derivative g) ≠ 0) :
    let B := ChartRing g
    let _ : IsDomain B := H.domain
    let _ : IsDiscreteValuationRing B := H.dvr
    let _ : Nontrivial B := H.domain.toNontrivial
    let _ : Module.Free A B := H.free
    Algebra.IsSeparable (FractionRing A) (FractionRing B) ∧
      differentIdeal A B = Ideal.span {(Ideal.Quotient.mk (Ideal.span {g})) (PowerSeries.derivative g)} := by
  let B := ChartRing g
  let _ : IsDomain B := H.domain
  let _ : IsDiscreteValuationRing B := H.dvr
  let _ : Nontrivial B := H.domain.toNontrivial
  let _ : Module.Free A B := H.free
  let _ : Module.Finite A B := H.finite
  let _ : FaithfulSMul A B := Module.Free.instFaithfulSMulOfNontrivial A B
  let _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let K := FractionRing A
  let L := FractionRing B
  let _ : FiniteDimensional K L := Module.Finite.of_isLocalization A B A⁰
  let x : B := coordinate g
  let q : A⟦X⟧ →+* B := Ideal.Quotient.mk (Ideal.span {g})
  obtain ⟨f, u, hfu, hf, hdegree⟩ := exists_eisenstein_factorization horder hconst
  have hm := hfu.isDistinguishedAt.monic
  have hi := hf.irreducible (maximalIdeal.isMaximal A).isPrime hm.isPrimitive
    (by simpa only [hdegree] using hd)
  have heval (a : A[X]) : q (a : A⟦X⟧) = aeval x a := by
    let φ := (Ideal.Quotient.mkₐ A (Ideal.span {g})).comp
      (Polynomial.coeToPowerSeries.algHom A : A[X] →ₐ[A] A⟦X⟧)
    have hφ : φ = aeval x := by
      apply Polynomial.algHom_ext
      simp only [φ, AlgHom.comp_apply, Polynomial.coeToPowerSeries.algHom_apply,
        Algebra.algebraMap_self, PowerSeries.map_id, Polynomial.coe_X, aeval_X]
      rfl
    exact DFunLike.congr_fun hφ a
  have hfspan : (Ideal.span {(f : A⟦X⟧)}) = Ideal.span {g} := by
    rw [hfu.eq_mul, Ideal.span_singleton_mul_right_unit hfu.isUnit]
  have hroot : aeval x f = 0 := (heval f).symm.trans <|
    Ideal.Quotient.eq_zero_iff_mem.mpr (hfspan ▸ Ideal.mem_span_singleton_self _)
  have hint : IsIntegral A x := Algebra.IsIntegral.isIntegral x
  let ξ := algebraMap B L x
  have hminK : minpoly K ξ = f.map (algebraMap A K) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic
    · exact hm.irreducible_iff_irreducible_map_fraction_map.mp hi
    · rw [aeval_map_algebraMap, aeval_algebraMap_apply, hroot, map_zero]
    · exact hm.map _
  have hmin : minpoly A x = f := by
    apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
    exact (minpoly.isIntegrallyClosed_eq_field_fractions K L hint).symm.trans hminK
  have hdiff : q (PowerSeries.derivative g) = aeval x (derivative f) * q u := by
    have h := congrArg PowerSeries.derivative hfu.eq_mul
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_coe] at h
    rw [h, map_add, map_mul, map_mul, heval, heval, hroot, zero_mul, zero_add, mul_comm]
  have hne' : aeval x (derivative f) ≠ 0 := by
    intro hz
    exact hne (by rw [hdiff, hz, zero_mul])
  have hderiv : aeval ξ (derivative (minpoly K ξ)) =
      algebraMap B L (aeval x (derivative f)) := by
    rw [hminK, derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hsep : IsSeparable K ξ := by
    apply (Polynomial.separable_iff_derivative_ne_zero
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral ξ))).mpr
    intro hz
    rw [hz, map_zero] at hderiv
    exact hne' ((IsFractionRing.injective B L) (hderiv.symm.trans (map_zero _).symm))
  have hK : IntermediateField.adjoin K {ξ} = ⊤ := by
    exact TauCeti.IntermediateField.adjoin_eq_top_of_algebra_adjoin_eq_top H.generated
  have hseparable : Algebra.IsSeparable K L := by
    have hsimple := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).mpr hsep
    rw [hK] at hsimple
    exact ⟨fun z ↦ IntermediateField.isSeparable_of_mem_isSeparable K L
      (L := ⊤) (by trivial : z ∈ (⊤ : IntermediateField K L))⟩
  let _ := hseparable
  refine ⟨hseparable, ?_⟩
  change differentIdeal A B = Ideal.span {q (PowerSeries.derivative g)}
  rw [TauCeti.differentIdeal_eq_span_aeval_derivative_minpoly A K L B x H.generated,
    hmin, hdiff, Ideal.span_singleton_mul_right_unit (hfu.isUnit.map q)]

end
end IgusaPrimitiveChart
