import DensityMordellLangProjectionChartRelations
import DensityMordellLangFormalNumeratorFrame
import DensityMordellLangFiniteTensorFractionDomain

/-! # Faithfulness of the selected normalization charts inside generic fields -/

namespace GonalityDensity

open AlgebraicGeometry MvPolynomial Finset HomogeneousLocalization
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra
universe u

/-- A field-valued representative of the generic point of a cone component
embeds every nonempty degree-zero chart of that component into the same field.
The images of the original coordinates are divided by the chosen linear form. -/
theorem exists_injective_projectionChart_genericField
    {k L α : Type u} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype α]
    (a : α → L) (ha : a ≠ 0) {n : ℕ} (M : Fin (n+1) → α → k) (i : Fin (n+1)) :
    let p := polynomialProjectivePointOver (k:=k) a ha (IsLocalRing.closedPoint L)
    let I := p.asHomogeneousIdeal
    let g := gradedPolynomialProjection I M
    let f := g (normalizedProjectionDenominator i 1)
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    let A := projectionSourceChart g i 1
    let : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    f ≠ 0 → ∃ (φ : A →ₐ[k] L) (t : L), Function.Injective φ ∧ t ≠ 0 ∧
      ∀ j, φ (projectionChartReadCone g i 1 (Ideal.Quotient.mk I.toIdeal (X j))) = t * a j := by
  intro p I g f ρ A hAk hf
  let H := I.quotientGrading
  have haI : a ∈ MvPolynomial.zeroLocus L I.toIdeal :=
    (mem_polynomialZeroLocus_iff_mem_projectiveZeroLocus I a ha).mpr (by
      change ∀ v ∈ I, v ∈ I
      exact fun _ h ↦ h)
  let χ : (MvPolynomial α k ⧸ I.toIdeal) →+* L := Ideal.Quotient.lift I.toIdeal (aeval a).toRingHom haI
  have hχ (d : ℕ) (v) (hv : v ∈ H d) : χ v = 0 ↔ v = 0 := by
    obtain ⟨P,hP,rfl⟩ := Submodule.mem_map.mp hv
    change aeval a P = 0 ↔ Ideal.Quotient.mk I.toIdeal P = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (homogeneousForm_mem_pointPrime_iff a ha hP).symm
  have hfg : f ∈ H 1 := g.map_mem ((isHomogeneous_X k i).C_mul (1:k)⁻¹)
  have hu : IsUnit (χ f) := isUnit_iff_ne_zero.mpr (mt (hχ _ f hfg).mp hf)
  let φ : A →ₐ[k] L := {
    toRingHom := Away.lift H χ hu
    commutes' := fun c ↦ by
      change Away.lift H χ hu (ρ (C c)) = _
      rw [projectionChartCoordinateHom_C_eq_readCone]
      change Away.lift H χ hu (coneToProjectiveChart H hfg (g (C c))) = _
      have hc : g (C c) ∈ H 0 := g.map_mem (isHomogeneous_C (Fin (n+1)) c)
      rw [coneToProjectiveChart_apply_homogeneous H hfg (g (C c)) hc,Away.lift_mk]
      simp only [pow_zero,inv_one,Units.val_one,mul_one]
      change aeval a (projectionPullback M (C c)) = _
      simp [projectionPullback] }
  have hi : Function.Injective φ := (injective_iff_map_eq_zero _).mpr (by
    intro w hw
    obtain ⟨d,v,hv,rfl⟩ := Away.mk_surjective H hfg w
    change Away.lift H χ hu _ = 0 at hw
    rw [Away.lift_mk] at hw
    have hz : v = 0 := (hχ _ v hv).mp ((mul_eq_zero.mp hw).resolve_right (Units.ne_zero _))
    apply HomogeneousLocalization.val_injective (Submonoid.powers f)
    simp [Away.val_mk,hz,Localization.mk_eq_mk'])
  refine ⟨φ,(χ f)⁻¹,hi,inv_ne_zero hu.ne_zero,fun j ↦ ?_⟩
  let v := Ideal.Quotient.mk I.toIdeal (X j)
  have hv : v ∈ H 1 := Submodule.mem_map.mpr ⟨X j,isHomogeneous_X k j,rfl⟩
  change Away.lift H χ hu (coneToProjectiveChart H hfg v) = _
  rw [coneToProjectiveChart_apply_homogeneous H hfg _ hv,Away.lift_mk,pow_one,
    Units.val_inv_eq_inv_val,hu.unit_spec,mul_comm]
  congr 1
  exact aeval_X a j

/-- Over a field, tensoring the factor injections preserves injectivity,
so integrality of a tensor of generic fields gives integrality of the
actual product of normalization charts. -/
theorem isDomain_finFieldTensor_of_factor_embeddings {k : Type u} [Field k]
    (n : ℕ) (A B : Fin n → CommAlgCat.{u} k)
    (φ : ∀ i, A i →ₐ[k] B i) (hφ : ∀ i, Function.Injective (φ i))
    [IsDomain (finFieldTensor k n B)] : IsDomain (finFieldTensor k n A) := by
  have aux (m : ℕ) (S T : Fin m → CommAlgCat.{u} k)
      (f : ∀ i, S i →ₐ[k] T i) (hf : ∀ i, Function.Injective (f i)) :
      ∃ e : finFieldTensor k m S →ₐ[k] finFieldTensor k m T, Function.Injective e := by
    induction m with
    | zero => exact ⟨AlgHom.id k k,fun _ _ h ↦ h⟩
    | succ m ih =>
      obtain ⟨e,he⟩ := ih (fun i ↦ S i.succ) (fun i ↦ T i.succ) (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
      exact ⟨Algebra.TensorProduct.map (f 0) e,
        TensorProduct.map_injective_of_flat_flat (f 0).toLinearMap e.toLinearMap (hf 0) he⟩
  obtain ⟨e,he⟩ := aux n A B φ hφ
  exact Function.Injective.isDomain e he

end GonalityDensity

#print axioms GonalityDensity.exists_injective_projectionChart_genericField
#print axioms GonalityDensity.isDomain_finFieldTensor_of_factor_embeddings
