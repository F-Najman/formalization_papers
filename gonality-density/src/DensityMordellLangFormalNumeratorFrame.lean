import DensityMordellLangLocalizedJetInput
import DensityMordellLangNormalizedAuxiliaryHeight
import DensityMordellLangAffineProductFieldTensor

/-! # Taylor expansion of a compatible numerator tuple on a product chart -/

open Finset MvPolynomial Height
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace GonalityDensity

universe u v

/-- Assemble the factor expansions into a single homomorphism on the
actual tensor algebra of affine factors. -/
noncomputable def finChartTensorLift {k : Type u} [Field k]
    {T : Type v} [CommRing T] [Algebra k T] :
    (n : ℕ) → (A : Fin n → CommAlgCat.{u} k) → (∀ i, A i →ₐ[k] T) →
      finFieldTensor k n A →ₐ[k] T
  | 0, _, _ => Algebra.ofId k T
  | n+1, A, φ => Algebra.TensorProduct.lift (φ 0)
      (finChartTensorLift n (fun i ↦ A i.succ) (fun i ↦ φ i.succ)) (fun _ _ ↦ Commute.all _ _)

theorem finChartTensorLift_include {k : Type u} [Field k] {T : Type v} [CommRing T] [Algebra k T]
    (n : ℕ) (A : Fin n → CommAlgCat.{u} k) (φ : ∀ i, A i →ₐ[k] T)
    (i : Fin n) (x : A i) :
    finChartTensorLift n A φ (finFieldTensorInclude k n A i x) = φ i x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert x
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro x
      change (Algebra.TensorProduct.lift (φ 0) _ _) (x ⊗ₜ[k] 1) = _
      simp
    · intro x
      change (Algebra.TensorProduct.lift (φ 0) _ _)
        (1 ⊗ₜ[k] (finFieldTensorInclude k n (fun i ↦ A i.succ) j x)) = _
      simpa using ih (fun i ↦ A i.succ) (fun i ↦ φ i.succ) j x

/-- Choose any frame entry nonzero at the point. Its numerator is nonzero
on the selected component. Dividing the remaining frame entries by this
entry gives the formal product identities needed in the jet estimate and
preserves the projective height of the evaluated frame. -/
theorem exists_formal_frame_for_selected_numerator {k A J σ : Type*}
    [Field k] [NumberField k] [CommRing A] [IsDomain A] [Algebra k A] [Finite J]
    (φ : A →ₐ[k] MvPowerSeries σ k) (u g : J → A)
    (hCross : ∀ i j, u i * g j = u j * g i)
    (hu : ∃ t, u t ≠ 0) (p : J) (hp : MvPowerSeries.constantCoeff (φ (g p)) ≠ 0) :
    u p ≠ 0 ∧ ∃ v : J → MvPowerSeries σ k, (∀ j, v j * φ (u p) = φ (u j)) ∧
      Height.logHeight (fun j ↦ MvPowerSeries.constantCoeff (v j)) =
        Height.logHeight (fun j ↦ MvPowerSeries.constantCoeff (φ (g j))) := by
  have hn : g p ≠ 0 := fun h ↦ hp (by simp [h])
  obtain ⟨i,hi⟩ := hu
  refine ⟨fun h ↦ mul_ne_zero hi hn ((hCross i p).trans (by rw [h,zero_mul])),?_⟩
  let U := (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hp)).unit
  have hU : (U : MvPowerSeries σ k) = φ (g p) := IsUnit.unit_spec _
  let v (j : J) := (↑(U⁻¹) : MvPowerSeries σ k) * φ (g j)
  have he (j) : v j * φ (u p) = φ (u j) := by
    calc _ = (↑(U⁻¹) : MvPowerSeries σ k)*(φ (u p)*φ (g j)) := by dsimp [v]; ring
         _ = (↑(U⁻¹) : MvPowerSeries σ k)*(φ (u j)*↑U) := by rw [← map_mul,hCross p j,map_mul,hU]
         _ = _ := by simp [← mul_assoc,mul_comm (φ (u j)) (↑U : MvPowerSeries σ k)]
  let c := MvPowerSeries.constantCoeff (↑(U⁻¹) : MvPowerSeries σ k)
  have hc : c ≠ 0 := (Units.isUnit _ |>.map MvPowerSeries.constantCoeff).ne_zero
  have hv : (fun j ↦ MvPowerSeries.constantCoeff (v j)) =
      c • (fun j ↦ MvPowerSeries.constantCoeff (φ (g j))) := by
    funext j
    simp [c,v,Pi.smul_apply,smul_eq_mul]
  exact ⟨v,he,hv ▸ Height.logHeight_smul_eq_logHeight _ hc⟩

end GonalityDensity

#print axioms GonalityDensity.finChartTensorLift_include
#print axioms GonalityDensity.exists_formal_frame_for_selected_numerator
