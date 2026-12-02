import DensityMordellLangQuotientRound4SliceRelation
import Mathlib.Tactic.Group

/-!
# The action fibre at the identity
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace GonalityDensity

noncomputable section

universe u v

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
  {C J T V P : D} [GrpObj C] [GrpObj J]
  (i : C ⟶ J) [IsMonHom i] (t : T ⟶ J)

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication of the ambient coordinate by the subgroup coordinate
is an automorphism of the product. -/
def cosetActionShear : C ⊗ J ≅ C ⊗ J where
  hom := lift (fst C J) (cosetSliceAction i (𝟙 J))
  inv := lift (fst C J) ((fst C J ≫ i)⁻¹ * snd C J)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [cosetSliceAction, MonObj.comp_mul, GrpObj.comp_inv]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [cosetSliceAction, MonObj.comp_mul]

set_option backward.isDefEq.respectTransparency false in
theorem cosetSliceAction_eq_shear (C J T : D) [GrpObj C] [GrpObj J]
    (i : C ⟶ J) [IsMonHom i] (t : T ⟶ J) :
    cosetSliceAction i t = (𝟙 C ⊗ₘ t) ≫ (cosetActionShear i).hom ≫ snd C J := by
  simp only [cosetActionShear, lift_snd, cosetSliceAction, MonObj.comp_mul,
    tensorHom_fst_assoc, tensorHom_snd, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The identity fibre of translating a test scheme is obtained by intersecting
that scheme with the subgroup, with inversion on the subgroup coordinate. -/
theorem isPullback_cosetSliceAction_one (a : V ⟶ C) (b : V ⟶ T)
    (h : IsPullback a b i t) :
    IsPullback (lift a⁻¹ b) (toUnit V) (cosetSliceAction i t) η[J] := by
  have hComm : lift a⁻¹ b ≫ cosetSliceAction i t = toUnit V ≫ η[J] := by
    rw [cosetSliceAction, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc,
      GrpObj.inv_comp, h.w, inv_mul_cancel, CategoryTheory.Hom.one_def]
  refine IsPullback.of_isLimit' ⟨hComm⟩ ?_
  let c (s : PullbackCone (cosetSliceAction i t) η[J]) := s.fst ≫ fst C T
  let d (s : PullbackCone (cosetSliceAction i t) η[J]) := s.fst ≫ snd C T
  have hOne (s : PullbackCone (cosetSliceAction i t) η[J]) : (c s ≫ i) * (d s ≫ t) = 1 := by
    have hs := s.condition
    rw [toUnit_unique s.snd (toUnit s.pt)] at hs
    simpa only [cosetSliceAction, MonObj.comp_mul, Category.assoc, c, d, CategoryTheory.Hom.one_def]
      using hs
  have hCD (s : PullbackCone (cosetSliceAction i t) η[J]) : (c s)⁻¹ ≫ i = d s ≫ t := by
    rw [GrpObj.inv_comp]
    calc
      (c s ≫ i)⁻¹ = (c s ≫ i)⁻¹ * ((c s ≫ i) * (d s ≫ t)) := by rw [hOne, _root_.mul_one]
      _ = _ := by group
  let l (s : PullbackCone (cosetSliceAction i t) η[J]) := h.lift (c s)⁻¹ (d s) (hCD s)
  have hl₁ (s) : l s ≫ a = (c s)⁻¹ := h.lift_fst _ _ _
  have hl₂ (s) : l s ≫ b = d s := h.lift_snd _ _ _
  refine PullbackCone.IsLimit.mk _ l ?_ (fun s ↦ toUnit_unique _ _) ?_
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, GrpObj.comp_inv, hl₁, inv_inv, c]
    · simp only [Category.assoc, lift_snd, hl₂, d]
  · intro s m h₁ h₂
    apply h.hom_ext
    · have he : m ≫ a⁻¹ = c s := by
        simpa only [Category.assoc, lift_fst, c] using congrArg (· ≫ fst C T) h₁
      rw [GrpObj.comp_inv] at he
      rw [hl₁, ← he, inv_inv]
    · rw [hl₂]
      simpa only [Category.assoc, lift_snd, d] using congrArg (· ≫ snd C T) h₁

omit [GrpObj J] in
set_option backward.isDefEq.respectTransparency false in
/-- The fibre of the product projection over a point is the other factor. -/
theorem isPullback_fst_point (e : 𝟙_ D ⟶ J) (P : D) :
    IsPullback (lift (toUnit P ≫ e) (𝟙 P)) (toUnit P) (fst J P) e := by
  refine IsPullback.of_isLimit' ⟨lift_fst _ _⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ snd J P) ?_ (fun _ ↦ toUnit_unique _ _) ?_
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc,
        toUnit_unique ((s.fst ≫ snd J P) ≫ toUnit P) s.snd, s.condition]
    · simp only [Category.assoc, lift_snd, Category.comp_id]
  · intro s m h₁ h₂
    simpa only [Category.assoc, lift_snd, Category.comp_id] using congrArg (· ≫ snd J P) h₁

#print axioms cosetSliceAction_eq_shear
#print axioms isPullback_cosetSliceAction_one
#print axioms isPullback_fst_point

end
end GonalityDensity
