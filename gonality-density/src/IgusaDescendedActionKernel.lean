import IgusaJointActionKernel
import TauCeti.FieldTheory.Galois.FixedField

/-! # The exact diagonal-sign kernel after forgetting an auxiliary tame level -/
open TauCeti IgusaGonality IgusaMarkedTower IgusaAuxiliaryCurve
namespace IgusaAuxiliaryFixedField
noncomputable section

/-- Artin's fixed-field theorem identifies the kernel of the descended
action with the image of the original kernel. -/
theorem quotientAction_ker {K L G Q : Type*} [Field K] [Field L] [Algebra K L] [Group G] [Finite G]
    [Group Q] (f : G →* Q) (ρ : G →* (L ≃ₐ[K] L)) (hf : Function.Surjective f) :
    (quotientAction f ρ hf).ker = ρ.ker.map f := by
  let A := f.ker.map ρ
  have : Finite A := Finite.of_surjective _ (ρ.subgroupMap_surjective f.ker)
  ext q
  constructor
  · obtain ⟨g,rfl⟩ := hf q
    intro hg
    have h : ρ g ∈ A := by
      rw [← IntermediateField.fixingSubgroup_fixedField_of_finite A,
        IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      let z : kernelFixed f ρ := ⟨x,hx⟩
      have hh := congrArg (fun a : kernelFixed f ρ ≃ₐ[K] kernelFixed f ρ => (a z : L))
        (MonoidHom.mem_ker.mp hg)
      exact (coe_quotientAction_reduction_apply f ρ hf g z).symm.trans hh
    obtain ⟨k,hk,he⟩ := h
    refine ⟨k⁻¹*g,?_,?_⟩
    · change ρ (k⁻¹*g) = 1
      rw [map_mul,map_inv,he,inv_mul_cancel]
    · rw [map_mul,map_inv,MonoidHom.mem_ker.mp hk,inv_one,one_mul]
  · rintro ⟨g,hg,rfl⟩
    apply MonoidHom.mem_ker.mpr
    ext x
    change (quotientAction f ρ hf (f g) x : L) = x
    rw [coe_quotientAction_reduction_apply, MonoidHom.mem_ker.mp hg]
    rfl

variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ} [NeZero M]
    [Fact p.Prime] [CharP K p] (T : Mark K p M) (hNM : N ∣ M)

/-- This also covers retained levels one and two, where the diagonal sign
can coincide with the identity. -/
theorem auxiliaryTameAction_kernel :
    (T.auxiliaryTameAction hNM).ker = signs p 0 N := by
  unfold IgusaMarkedTower.Mark.auxiliaryTameAction
  rw [quotientAction_ker, IgusaTameKernel.tame_kernel_all, signs, MonoidHom.map_zpowers,
    tameReduction_diagonalSign]

theorem auxiliaryPositiveAction_kernel (n : ℕ) :
    (T.auxiliaryPositiveAction hNM n).ker = signs p (n+1) N := by
  unfold IgusaMarkedTower.Mark.auxiliaryPositiveAction
  rw [quotientAction_ker, T.joint_kernel, signs, MonoidHom.map_zpowers, tameReduction_diagonalSign]

#print axioms auxiliaryTameAction_kernel
#print axioms auxiliaryPositiveAction_kernel
end
end IgusaAuxiliaryFixedField
