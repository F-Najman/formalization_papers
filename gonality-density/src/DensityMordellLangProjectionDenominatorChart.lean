import DensityMordellLangUniformAffineProjectionLifts
import Mathlib.Algebra.MvPolynomial.Equiv
import DensityMordellLangProjectiveBlockEquation

/-! # The centre at infinity of an actual projective denominator chart -/

namespace GonalityDensity

open MvPolynomial Finsupp

/-- Setting the chosen projective denominator to a specified value, using
`none` for the omitted variable. -/
noncomputable def projectionDenominatorSpecialization
    {k τ : Type*} [CommRing k] (a : k) :
    MvPolynomial (Option τ) k →+* MvPolynomial τ k :=
  (Polynomial.evalRingHom (MvPolynomial.C a)).comp
    (MvPolynomial.optionEquivLeft k τ).toRingEquiv.toRingHom

/-- The affine equation obtained by setting the denominator to one has
unchanged top layer: it is the full homogeneous section with the denominator
set to zero. -/
theorem homogeneousComponent_projectionDenominatorSpecialization_one
    {k τ : Type*} [Field k] [Fintype τ] {F : MvPolynomial (Option τ) k}
    {d : ℕ} (hF : F.IsHomogeneous d) :
    homogeneousComponent d (projectionDenominatorSpecialization 1 F) =
      projectionDenominatorSpecialization 0 F := by
  classical
  let f₁ : MvPolynomial (Option τ) k →+* MvPolynomial τ k :=
    projectionDenominatorSpecialization 1
  let f₀ : MvPolynomial (Option τ) k →+* MvPolynomial τ k :=
    projectionDenominatorSpecialization 0
  have hm (a : k) (s : Option τ →₀ ℕ) (c : k) :
      projectionDenominatorSpecialization a (MvPolynomial.monomial s c) =
        MvPolynomial.monomial s.some (c * a^(s none)) := by
    change (MvPolynomial.optionEquivLeft k τ (MvPolynomial.monomial s c)).eval
      (MvPolynomial.C a) = _
    rw [MvPolynomial.optionEquivLeft_monomial, Polynomial.eval_monomial, ← map_pow,
      mul_comm _ (C (a ^ (s none))), C_mul_monomial]
    congr 1
    ring
  change homogeneousComponent d (f₁ F) = f₀ F
  rw [F.as_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hdeg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (MvPolynomial.mem_support_iff.mp hs)
  have he : s none + s.some.degree = d := by
    simpa only [Finsupp.degree_eq_sum, Fintype.sum_option, Finsupp.some_apply] using hdeg
  change homogeneousComponent d (projectionDenominatorSpecialization 1
    (MvPolynomial.monomial s (F.coeff s))) =
      projectionDenominatorSpecialization 0 (MvPolynomial.monomial s (F.coeff s))
  rw [hm, hm]
  simp only [one_pow, mul_one]
  rw [homogeneousComponent_of_mem (isHomogeneous_monomial _ (rfl : s.some.degree = _))]
  by_cases hn : s none = 0
  · have hh : d = s.some.degree := by omega
    simp [hn, hh]
  · have hh : d ≠ s.some.degree := by omega
    simp [hh, zero_pow hn]

/-- The selected denominator specialization is ordinary substitution of
that constant. -/
theorem projectionDenominatorSpecialization_eq_aeval
    {k τ : Type*} [Field k] (a : k) :
    projectionDenominatorSpecialization (τ := τ) a =
      (MvPolynomial.aeval (R := k) (fun v : Option τ => v.elim (C a) X)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro b
    change (MvPolynomial.optionEquivLeft k τ (C b)).eval (C a) = _
    simp [optionEquivLeft_C]
  · intro v
    change (MvPolynomial.optionEquivLeft k τ (X v)).eval (C a) = _
    cases v <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

/-- On the affine chart the full equation stays within the degree of the
original homogeneous cut. -/
theorem totalDegree_projectionDenominatorSpecialization_one
    {k τ : Type*} [Field k] (F : MvPolynomial (Option τ) k) :
    (projectionDenominatorSpecialization 1 F).totalDegree ≤ F.totalDegree := by
  rw [projectionDenominatorSpecialization_eq_aeval, map_one]
  exact (totalDegree_aeval_le F (fun v _ => by cases v <;> simp)).trans_eq (mul_one _)

/-- Substitution of one for the projective denominator preserves coefficient
height on a homogeneous input. -/
theorem logHeight_projectionDenominatorSpecialization_one
    {k τ : Type*} [Field k] [NumberField k] [Fintype τ]
    {F : MvPolynomial (Option τ) k} {d : ℕ} (hF : F.IsHomogeneous d) :
    (projectionDenominatorSpecialization 1 F).logHeight = F.logHeight := by
  classical
  let m := Fintype.card τ
  let e : τ ≃ Fin m := Fintype.equivFin τ
  let E : Option τ ≃ Fin (m+1) := (Equiv.optionCongr e).trans (_root_.finSuccEquiv m).symm
  let Q := MvPolynomial.rename E F
  have hQ : Q.IsHomogeneous d := by
    intro w hw
    have hw' : w ∈ Q.support := MvPolynomial.mem_support_iff.mpr hw
    change w ∈ (MvPolynomial.rename E F).support at hw'
    rw [support_rename_of_injective E.injective] at hw'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw'
    change (Finsupp.mapDomain E v).weight (fun _ => 1) = d
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_mapDomain, Finsupp.degree_eq_weight_one]
    exact hF (MvPolynomial.mem_support_iff.mp hv)
  have heq : (MvPolynomial.rename (R := k) e).toRingHom.comp
      (projectionDenominatorSpecialization 1) =
      (TauCeti.dehomogenize (R := k) (0 : Fin (m+1))).toRingHom.comp
        (MvPolynomial.rename E).toRingHom := by
    rw [projectionDenominatorSpecialization_eq_aeval, map_one]
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [TauCeti.dehomogenize]
    · intro i
      cases i with
      | none => simp [E]
      | some a => simp [E]
  have hv : MvPolynomial.rename e (projectionDenominatorSpecialization 1 F) =
      TauCeti.dehomogenize (0 : Fin (m+1)) Q :=
    DFunLike.congr_fun heq F
  calc
    _ = (MvPolynomial.rename e (projectionDenominatorSpecialization 1 F)).logHeight :=
      (logHeight_rename _ e.injective).symm
    _ = (TauCeti.dehomogenize (0 : Fin (m+1)) Q).logHeight := congrArg MvPolynomial.logHeight hv
    _ = Q.logHeight := logHeight_dehomogenize_of_isHomogeneous _ hQ
    _ = F.logHeight := logHeight_rename _ E.injective

/-- The centre of the actual affine chart is exactly the original cone
centre: all projected variables, including the omitted denominator, vanish. -/
theorem affine_chart_center_eq_cone_center
    {k σ : Type*} [Field k] [Fintype σ] {n d : ℕ}
    {F : MvPolynomial (Option (σ ⊕ Fin n)) k} (hF : F.IsHomogeneous d) :
    homogeneousProjectionCenterCut
      (homogeneousComponent d (projectionDenominatorSpecialization 1 F)) =
      MvPolynomial.aeval (fun v : Option (σ ⊕ Fin n) =>
        v.elim (0 : MvPolynomial σ k) (Sum.elim X (fun _ => 0))) F := by
  let c : MvPolynomial (σ ⊕ Fin n) k →+* MvPolynomial σ k :=
    (MvPolynomial.map MvPolynomial.constantCoeff).comp
      (MvPolynomial.sumAlgEquiv k σ (Fin n)).toRingEquiv.toRingHom
  have hc : c = (MvPolynomial.aeval (R := k)
      (Sum.elim (X : σ → MvPolynomial σ k) (fun _ : Fin n => 0))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.map MvPolynomial.constantCoeff
        (MvPolynomial.sumAlgEquiv k σ (Fin n) (C a)) = _
      simp [sumAlgEquiv_C_inl]
    · intro v
      change MvPolynomial.map MvPolynomial.constantCoeff
        (MvPolynomial.sumAlgEquiv k σ (Fin n) (X v)) = _
      cases v <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  rw [homogeneousComponent_projectionDenominatorSpecialization_one hF]
  change c (projectionDenominatorSpecialization 0 F) = _
  rw [hc, projectionDenominatorSpecialization_eq_aeval, map_zero]
  have he : (MvPolynomial.aeval (R := k) (Sum.elim X (fun _ : Fin n => 0))).comp
      (MvPolynomial.aeval (fun v : Option (σ ⊕ Fin n) =>
        v.elim (0 : MvPolynomial (σ ⊕ Fin n) k) X)) =
      MvPolynomial.aeval (fun v : Option (σ ⊕ Fin n) =>
        v.elim (0 : MvPolynomial σ k) (Sum.elim X (fun _ => 0))) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v <;> simp
  exact AlgHom.congr_fun he F

#print axioms homogeneousComponent_projectionDenominatorSpecialization_one
#print axioms totalDegree_projectionDenominatorSpecialization_one
#print axioms logHeight_projectionDenominatorSpecialization_one
#print axioms affine_chart_center_eq_cone_center

end GonalityDensity
