import IgusaTowerGonality

/-! The quotient action on the fixed field of the kernel of a group surjection. -/

namespace IgusaAuxiliaryFixedField

open scoped IntermediateField

variable {K L G Q : Type*} [Field K] [Field L] [Algebra K L] [Group G] [Group Q]
variable (f : G →* Q) (ρ : G →* (L ≃ₐ[K] L))

/-- The subfield of the fine field fixed by the kernel of the group reduction. -/
abbrev kernelFixed : IntermediateField K L := IntermediateField.fixedField (f.ker.map ρ)

private theorem preserves_kernelFixed (g : G) {x : L} (hx : x ∈ kernelFixed f ρ) :
    ρ g x ∈ kernelFixed f ρ := by
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  rintro _ ⟨h, hh, rfl⟩
  have hc : g⁻¹ * h * g ∈ f.ker := by
    apply MonoidHom.mem_ker.mpr
    simp [MonoidHom.mem_ker.mp hh]
  have hmul : h * g = g * (g⁻¹ * h * g) := by group
  calc
    ρ h (ρ g x) = ρ (h * g) x := by rw [map_mul]; rfl
    _ = ρ g (ρ (g⁻¹ * h * g) x) := by rw [hmul, map_mul ρ g]; rfl
    _ = ρ g x := by rw [hx _ (Subgroup.mem_map.mpr ⟨_, hc, rfl⟩)]

private theorem map_kernelFixed (g : G) :
    (kernelFixed f ρ).map (ρ g).toAlgHom = kernelFixed f ρ := by
  ext x
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact preserves_kernelFixed f ρ g hy
  · intro hx
    refine ⟨ρ g⁻¹ x, preserves_kernelFixed f ρ g⁻¹ hx, ?_⟩
    change ρ g (ρ g⁻¹ x) = x
    rw [map_inv]
    exact (ρ g).apply_symm_apply x

/-- The fine group action restricts to the kernel fixed field. -/
noncomputable def restrictAction : G →* (kernelFixed f ρ ≃ₐ[K] kernelFixed f ρ) where
  toFun g := ((kernelFixed f ρ).equivMap (ρ g).toAlgHom).trans
    (IntermediateField.equivOfEq (map_kernelFixed f ρ g))
  map_one' := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    change ρ 1 (x : L) = x
    rw [map_one]
    rfl
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    change ρ (g * h) (x : L) = ρ g (ρ h x)
    rw [map_mul]
    rfl

@[simp] theorem coe_restrictAction_apply (g : G) (x : kernelFixed f ρ) :
    (restrictAction f ρ g x : L) = ρ g x := rfl

private theorem ker_le_restrictAction : f.ker ≤ (restrictAction f ρ).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact (IntermediateField.mem_fixedField_iff _ _).mp x.property _
    (Subgroup.mem_map.mpr ⟨g, hg, rfl⟩)

/-- The action of the quotient group on the kernel fixed field. -/
noncomputable def quotientAction (hf : Function.Surjective f) :
    Q →* (kernelFixed f ρ ≃ₐ[K] kernelFixed f ρ) :=
  (QuotientGroup.lift f.ker (restrictAction f ρ) (ker_le_restrictAction f ρ)).comp
    (QuotientGroup.liftEquiv f.ker hf rfl).symm.toMonoidHom

@[simp] theorem quotientAction_reduction (hf : Function.Surjective f) (g : G) :
    quotientAction f ρ hf (f g) = restrictAction f ρ g := by
  have hg : (QuotientGroup.liftEquiv f.ker hf rfl).symm (f g) =
      QuotientGroup.mk' f.ker g := by
    apply (QuotientGroup.liftEquiv f.ker hf rfl).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  show QuotientGroup.lift f.ker (restrictAction f ρ) (ker_le_restrictAction f ρ)
    ((QuotientGroup.liftEquiv f.ker hf rfl).symm (f g)) = _
  rw [hg]
  rfl

@[simp] theorem coe_quotientAction_reduction_apply (hf : Function.Surjective f) (g : G)
    (x : kernelFixed f ρ) : (quotientAction f ρ hf (f g) x : L) = ρ g x := by
  rw [quotientAction_reduction, coe_restrictAction_apply]

/-- Inside the fine field, iterated invariants are the invariants of the pulled-back subgroup. -/
theorem map_fixedField_quotientAction (hf : Function.Surjective f) (H : Subgroup Q) :
    (IntermediateField.fixedField (H.map (quotientAction f ρ hf))).map (kernelFixed f ρ).val =
      IntermediateField.fixedField ((H.comap f).map ρ) :=
  IgusaGonality.map_fixedField_eq_fixedField_comap f hf (kernelFixed f ρ).val
    (quotientAction f ρ hf) ρ H (coe_quotientAction_reduction_apply f ρ hf) (by simp)

/-- The algebra equivalence between iterated invariants and the pulled-back fixed field
is induced by inclusion into the fine field. -/
noncomputable def fixedFieldEquiv (hf : Function.Surjective f) (H : Subgroup Q) :
    IntermediateField.fixedField (H.map (quotientAction f ρ hf)) ≃ₐ[K]
      IntermediateField.fixedField ((H.comap f).map ρ) :=
  ((IntermediateField.fixedField (H.map (quotientAction f ρ hf))).equivMap
    (kernelFixed f ρ).val).trans
      (IntermediateField.equivOfEq (map_fixedField_quotientAction f ρ hf H))

@[simp] theorem coe_fixedFieldEquiv_apply (hf : Function.Surjective f) (H : Subgroup Q)
    (x : IntermediateField.fixedField (H.map (quotientAction f ρ hf))) :
    (fixedFieldEquiv f ρ hf H x : L) = ((x : kernelFixed f ρ) : L) := rfl

#print axioms quotientAction
#print axioms coe_quotientAction_reduction_apply
#print axioms map_fixedField_quotientAction
#print axioms fixedFieldEquiv
#print axioms coe_fixedFieldEquiv_apply

end IgusaAuxiliaryFixedField
