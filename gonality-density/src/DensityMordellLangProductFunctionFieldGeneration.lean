import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import DensityMordellLangBlockWordSpanning

namespace GonalityDensity

/-- If the finite projected function field is the fraction field of the
actual coordinate domain, the original coordinates generate it as an
algebra over the projection field. -/
theorem adjoin_image_eq_top_of_coordinate_domain
    {k K A L I : Type*} [Field k] [Field K] [Field L] [CommRing A] [IsDomain A]
    [Algebra k K] [Algebra k A] [Algebra k L] [Algebra K L] [Algebra A L]
    [IsScalarTower k K L] [IsScalarTower k A L] [IsFractionRing A L]
    [Module.Finite K L] (x : I → A)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) :
    Algebra.adjoin K (Set.range (fun i ↦ algebraMap A L (x i))) = ⊤ := by
  let W := IntermediateField.adjoin K (Set.range (fun i ↦ algebraMap A L (x i)))
  have hW (a : A) : algebraMap A L a ∈ W := by
    have ha : a ∈ Algebra.adjoin k (Set.range x) := hx.symm ▸ (show a ∈ (⊤ : Subalgebra k A) by simp)
    induction ha using Algebra.adjoin_induction with
    | mem a h =>
      obtain ⟨i,rfl⟩ := h
      exact IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply k A L, IsScalarTower.algebraMap_apply k K L]
      exact W.algebraMap_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact W.add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [map_mul]
      exact W.mul_mem ha hb
  have he : W = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A z
    exact W.div_mem (hW a) (hW b)
  rw [← IntermediateField.adjoin_toSubalgebra]
  change W.toSubalgebra = ⊤
  rw [he]
  rfl

end GonalityDensity

#print axioms GonalityDensity.adjoin_image_eq_top_of_coordinate_domain
