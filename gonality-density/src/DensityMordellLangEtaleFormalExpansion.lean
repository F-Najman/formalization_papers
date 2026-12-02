import DensityMordellLangEtaleDerivatives
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# Formal expansion at an étale residue point

The residue specialization lifts along the ideal of the variables in
the completed polynomial ring. Its coordinate series are the actual
residue values plus the independent formal variables.
-/

open MvPolynomial Finsupp

namespace GonalityDensity

noncomputable section

variable {k σ A F : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable [CommRing F] [Algebra k F]
variable [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
variable [Algebra.FormallyEtale (MvPolynomial σ k) A]

set_option backward.isDefEq.respectTransparency false in
/-- Construct a multivariate formal Taylor expansion on an actual
formally étale chart, at any residue specialization. -/
theorem exists_etaleFormalExpansion [Finite σ] (φ : A →ₐ[k] F) :
    ∃ τ : A →ₐ[k] MvPowerSeries σ F,
      (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
      (∀ i : σ, τ (etaleCoordinate (k := k) i) =
        MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i) := by
  let R := MvPolynomial σ k
  let S := MvPolynomial σ F
  let I : Ideal S := MvPolynomial.idealOfVars σ F
  let s (i : σ) : S := MvPolynomial.C (φ (etaleCoordinate (k := k) i)) + MvPolynomial.X i
  let g : R →ₐ[k] S := MvPolynomial.aeval s
  let : Algebra R S := g.toRingHom.toAlgebra
  let q : S →+* S ⧸ I := Ideal.Quotient.mk I
  let ψ₀ : A →+* S ⧸ I := (q.comp MvPolynomial.C).comp φ.toRingHom
  have hX (i : σ) : q (MvPolynomial.X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  have hψ : ψ₀.comp (algebraMap R A) = q.comp g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change q (MvPolynomial.C (φ (algebraMap R A (MvPolynomial.C c)))) = q (g (MvPolynomial.C c))
      rw [show algebraMap R A (MvPolynomial.C c) = algebraMap k A c from
        (IsScalarTower.algebraMap_apply k R A c).symm, φ.commutes,
        show g (MvPolynomial.C c) = MvPolynomial.C (algebraMap k F c) from MvPolynomial.aeval_C _ _]
    · intro i
      change q (MvPolynomial.C (φ (etaleCoordinate (k := k) i))) = q (g (MvPolynomial.X i))
      rw [show g (MvPolynomial.X i) = s i from MvPolynomial.aeval_X _ _,
        show s i = _ from rfl, map_add, hX, add_zero]
  let ψ : A →ₐ[R] S ⧸ I := {
    toRingHom := ψ₀
    commutes' t := DFunLike.congr_fun hψ t }
  obtain ⟨G, hG⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq ψ
  let E := MvPowerSeries.toAdicCompletionAlgEquiv σ F
  let T : A →+* MvPowerSeries σ F := E.symm.toRingHom.comp G.toRingHom
  have hT (x : R) : T (algebraMap R A x) = (g x : MvPowerSeries σ F) := by
    change E.symm (G (algebraMap R A x)) = _
    rw [G.commutes, IsScalarTower.algebraMap_apply R S (AdicCompletion I S)]
    apply E.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (MvPowerSeries.toAdicCompletion_coe (g x)).symm
  let τ : A →ₐ[k] MvPowerSeries σ F := {
    toRingHom := T
    commutes' t := by
      change T (algebraMap k A t) = _
      rw [IsScalarTower.algebraMap_apply k R A, hT]
      change (((g (MvPolynomial.C t) : S)) : MvPowerSeries σ F) = _
      rw [show g (MvPolynomial.C t) = MvPolynomial.C (algebraMap k F t) from
        MvPolynomial.aeval_C _ _]
      exact (MvPolynomial.coe_C (algebraMap k F t)).trans MvPowerSeries.algebraMap_apply.symm
  }
  refine ⟨τ, ?_, fun i => ?_⟩
  · intro a
    let q₀ : S ⧸ I →+* F := Ideal.Quotient.lift I MvPolynomial.constantCoeff
      (fun p hp => by
        have hi : I ≤ RingHom.ker (MvPolynomial.constantCoeff : S →+* F) := by
          apply Ideal.span_le.mpr
          rintro p ⟨i, rfl⟩
          simp [RingHom.mem_ker]
        exact hi hp)
    have hQa := DFunLike.congr_fun hG a
    change AdicCompletion.evalOneₐ I (G a) = q (MvPolynomial.C (φ a)) at hQa
    rw [show G a = E (τ a) from (E.apply_symm_apply (G a)).symm] at hQa
    have hEval : AdicCompletion.evalOneₐ I (E (τ a)) = q (MvPowerSeries.truncTotal 1 (τ a)) := rfl
    rw [hEval] at hQa
    have h := congrArg q₀ hQa
    change (MvPowerSeries.truncTotal 1 (τ a)).constantCoeff = (MvPolynomial.C (φ a) : S).constantCoeff at h
    simpa [MvPowerSeries.constantCoeff_truncTotal_eq_ite] using h
  · change T (algebraMap R A (MvPolynomial.X i)) = _
    rw [hT, show g (MvPolynomial.X i) = s i from MvPolynomial.aeval_X _ _]
    change MvPolynomial.coeToMvPowerSeries.ringHom
      (MvPolynomial.C (φ (etaleCoordinate (k := k) i)) + MvPolynomial.X i) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (MvPolynomial.coe_C _) (MvPolynomial.coe_X i)

end
end GonalityDensity

#print axioms GonalityDensity.exists_etaleFormalExpansion
