import IgusaAuxiliaryFixedField
/-! # Comparison of quotient function fields along an equivariant pullback -/
namespace IgusaAuxiliaryDescent
noncomputable section
variable {K E L G Q : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Group G] [Group Q] (f : G →* Q) (ρ : G →* (E ≃ₐ[K] E)) (τ : Q →* (L ≃ₐ[K] L))
  (j : L →ₐ[K] E)
  (eqv : ∀ g z, j (τ (f g) z) = ρ g (j z))
  (desc : j.fieldRange = IgusaAuxiliaryFixedField.kernelFixed f ρ)

include eqv desc in
/-- Pulling functions back identifies the quotient fields if the small field
is the field fixed by the geometric kernel. -/
theorem map_fixedField_reduction (hf : Function.Surjective f) (H : Subgroup Q) :
    (IntermediateField.fixedField (H.map τ)).map j =
      IntermediateField.fixedField ((H.comap f).map ρ) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z ∈ IntermediateField.fixedField (H.map τ) at hz
    change j z ∈ _
    rw [IntermediateField.mem_fixedField_iff] at hz ⊢
    rintro _ ⟨g,hg,rfl⟩
    rw [← eqv, hz _ ⟨_,hg,rfl⟩]
  · intro hx
    have fixed := (IntermediateField.mem_fixedField_iff _ _).mp hx
    have hk : x ∈ j.fieldRange := by
      rw [desc, IgusaAuxiliaryFixedField.kernelFixed, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨g,hg,rfl⟩
      exact fixed _ ⟨g,show f g ∈ H from (MonoidHom.mem_ker.mp hg) ▸ H.one_mem,rfl⟩
    obtain ⟨z,rfl⟩ := hk
    refine ⟨z,?_,rfl⟩
    change z ∈ IntermediateField.fixedField (H.map τ)
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨g,rfl⟩ := hf q
    apply j.injective
    exact (eqv g z).trans (fixed _ ⟨g,hq,rfl⟩)

/-- This equivalence acts by the original geometric pullback on each rational function. -/
def fixedFieldPullbackEquiv (hf : Function.Surjective f) (H : Subgroup Q) :
    IntermediateField.fixedField (H.map τ) ≃ₐ[K]
      IntermediateField.fixedField ((H.comap f).map ρ) :=
  ((IntermediateField.fixedField (H.map τ)).equivMap j).trans
    (IntermediateField.equivOfEq (map_fixedField_reduction f ρ τ j eqv desc hf H))

end
end IgusaAuxiliaryDescent
