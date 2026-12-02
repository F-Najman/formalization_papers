import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.CategoryTheory.Monoidal.Grp.Difference
import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The actual equivalence relation on a transverse slice

The relation is the scheme-theoretic inverse image of the subgroup by
the difference map. Its projections are étale when the translated
slice gives an étale map to the ambient group.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u v

section Categorical

variable {D : Type u} [Category.{v} D] [HasPullbacks D]
  [CartesianMonoidalCategory D] [BraidedCategory D]
  {C J T : D} [GrpObj C] [GrpObj J]
  (i : C ⟶ J) (t : T ⟶ J)

/-- The inverse image of the subgroup by the difference map of a slice. -/
abbrev cosetSliceRelation : D := pullback (TauCeti.GrpObj.difference t) i

/-- The first projection of the same-coset relation on a slice. -/
abbrev cosetSliceFst : cosetSliceRelation i t ⟶ T :=
  pullback.fst (TauCeti.GrpObj.difference t) i ≫ fst T T

/-- The second projection of the same-coset relation on a slice. -/
abbrev cosetSliceSnd : cosetSliceRelation i t ⟶ T :=
  pullback.fst (TauCeti.GrpObj.difference t) i ≫ snd T T

/-- Translation of a slice point by a subgroup point. -/
abbrev cosetSliceAction : C ⊗ T ⟶ J :=
  (fst C T ≫ i) * (snd C T ≫ t)

/-- Recovering the subgroup element and the first slice coordinate. -/
abbrev cosetSliceWitness : cosetSliceRelation i t ⟶ C ⊗ T :=
  lift (pullback.snd (TauCeti.GrpObj.difference t) i) (cosetSliceFst i t)

set_option backward.isDefEq.respectTransparency false in
omit [BraidedCategory D] [GrpObj C] in
/-- On arbitrary tests, the actual relation identifies precisely points
whose difference factors through the subgroup. -/
theorem cosetSliceRelation_iff {Z : D} (x y : Z ⟶ T) :
    TauCeti.CategoryTheory.Rel.ofPairHom (cosetSliceFst i t) (cosetSliceSnd i t) Z x y ↔
      ∃ c : Z ⟶ C, (y ≫ t) / (x ≫ t) = c ≫ i := by
  constructor
  · rintro ⟨r, hx, hy⟩
    let d := TauCeti.GrpObj.difference t
    let π := pullback.fst d i
    let k := pullback.snd d i
    have hxy : lift x y = r ≫ π := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa only [lift_fst, Category.assoc] using hx.symm
      · simpa only [lift_snd, Category.assoc] using hy.symm
    refine ⟨r ≫ k, ?_⟩
    rw [← TauCeti.GrpObj.lift_comp_difference, hxy, Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm
  · rintro ⟨c, hc⟩
    let r := pullback.lift (lift x y) c ((TauCeti.GrpObj.lift_comp_difference x y t).trans hc)
    exact ⟨r, by simp [r], by simp [r]⟩

omit [BraidedCategory D] in
set_option backward.isDefEq.respectTransparency false in
/-- The two projections form an internal equivalence relation. -/
theorem isEquivalenceRelation_cosetSlice [IsMonHom i] [Mono i] :
    IsEquivalenceRelation (cosetSliceFst i t) (cosetSliceSnd i t) := by
  refine TauCeti.CategoryTheory.isEquivalenceRelation_iff.mpr ⟨?_, ?_⟩
  · have hMono : Mono (pullback.fst (TauCeti.GrpObj.difference t) i) := inferInstance
    refine ⟨fun Z a b ha hb ↦ (cancel_mono (pullback.fst (TauCeti.GrpObj.difference t) i)).mp ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc] using ha
    · simpa only [Category.assoc] using hb
  · intro Z
    constructor
    · intro a
      apply (cosetSliceRelation_iff i t a a).mpr
      exact ⟨1, by rw [div_self', MonObj.one_comp]⟩
    · intro a b hab
      obtain ⟨c, hc⟩ := (cosetSliceRelation_iff i t a b).mp hab
      apply (cosetSliceRelation_iff i t b a).mpr
      refine ⟨c⁻¹, ?_⟩
      rw [GrpObj.inv_comp, ← hc, inv_div]
    · intro a b c hab hbc
      obtain ⟨d, hd⟩ := (cosetSliceRelation_iff i t a b).mp hab
      obtain ⟨e, he⟩ := (cosetSliceRelation_iff i t b c).mp hbc
      apply (cosetSliceRelation_iff i t a c).mpr
      refine ⟨e * d, ?_⟩
      rw [MonObj.mul_comp, ← he, ← hd, div_mul_div_cancel]

set_option backward.isDefEq.respectTransparency false in
omit [BraidedCategory D] [GrpObj C] in
/-- The second relation projection is the base change of the translated
slice map along the inclusion of the slice into the ambient group. -/
theorem isPullback_cosetSliceSnd :
    IsPullback (cosetSliceWitness i t) (cosetSliceSnd i t) (cosetSliceAction i t) t := by
  let d := TauCeti.GrpObj.difference t
  let π := pullback.fst d i
  let k := pullback.snd d i
  let p := cosetSliceFst i t
  let q := cosetSliceSnd i t
  let a := cosetSliceAction i t
  let b := cosetSliceWitness i t
  have hD : (q ≫ t) / (p ≫ t) = k ≫ i := by
    simpa only [d, TauCeti.GrpObj.difference_def, GrpObj.comp_div, p, q, Category.assoc] using
      (pullback.condition (f := d) (g := i))
  have hComm : b ≫ a = q ≫ t := by
    change lift k p ≫ ((fst C T ≫ i) * (snd C T ≫ t)) = q ≫ t
    simp only [MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, ← hD, div_mul_cancel]
  refine IsPullback.of_isLimit' ⟨hComm⟩ ?_
  let j (s : PullbackCone a t) := s.fst ≫ fst C T
  let l (s : PullbackCone a t) := s.fst ≫ snd C T
  have hS (s : PullbackCone a t) : (s.snd ≫ t) / (l s ≫ t) = j s ≫ i := by
    rw [← s.condition]
    change (s.fst ≫ ((fst C T ≫ i) * (snd C T ≫ t))) / (l s ≫ t) = j s ≫ i
    simp [MonObj.comp_mul, l, j, ← Category.assoc]
  let w (s : PullbackCone a t) : s.pt ⟶ cosetSliceRelation i t :=
    pullback.lift (lift (l s) s.snd) (j s)
      ((TauCeti.GrpObj.lift_comp_difference _ _ _).trans (hS s))
  have hw₁ (s : PullbackCone a t) : w s ≫ p = l s := by
    simp [p, w]
  have hw₂ (s : PullbackCone a t) : w s ≫ q = s.snd := by
    simp [q, w]
  have hw₃ (s : PullbackCone a t) : w s ≫ k = j s := pullback.lift_snd _ _ _
  refine PullbackCone.IsLimit.mk _ w ?_ hw₂ ?_
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · simpa [b, cosetSliceWitness, j] using hw₃ s
    · simpa [b, cosetSliceWitness, l] using hw₁ s
  · intro s e he₁ he₂
    have hπ : e ≫ p = l s := by
      simpa only [Category.assoc, b, cosetSliceWitness, lift_snd] using
        congrArg (· ≫ snd C T) he₁
    have hk : e ≫ k = j s := by
      simpa only [Category.assoc, b, cosetSliceWitness, lift_fst] using
        congrArg (· ≫ fst C T) he₁
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simpa only [Category.assoc, p] using hπ.trans (hw₁ s).symm
      · simpa only [Category.assoc, q] using he₂.trans (hw₂ s).symm
    · exact hk.trans (hw₃ s).symm

end Categorical

section Schemes

variable {k : Type u} [Field k] {J C : AbelianVariety k} {T : Over (Spec (.of k))}
  (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left]
  (t : T ⟶ J.toOver)

set_option backward.isDefEq.respectTransparency false in
/-- An affine slice has an affine scheme-theoretic relation. If translation
of the slice by the subgroup is étale, both projections are étale. -/
theorem cosetSliceRelation_affine_etale
    [IsAffine T.left] [Etale (cosetSliceAction i t).left] :
    IsAffine (cosetSliceRelation i t).left ∧
      Etale (cosetSliceFst i t).left ∧ Etale (cosetSliceSnd i t).left := by
  let B := Spec (.of k)
  have : Mono i := Over.mono_of_mono_left i
  have hi := isEquivalenceRelation_cosetSlice i t
  have : Etale (cosetSliceSnd i t).left :=
    MorphismProperty.of_isPullback (P := @Etale)
      ((isPullback_cosetSliceSnd i t).map (Over.forget B))
      (show Etale (cosetSliceAction i t).left from inferInstance)
  have : IsIso hi.symm.left := (Over.forget B).map_isIso hi.symm
  have h₁ : Etale (cosetSliceFst i t).left := by
    have he := congrArg Over.Hom.left hi.symmetry₂
    change hi.symm.left ≫ (cosetSliceSnd i t).left = _ at he
    rw [← he]
    infer_instance
  have hc : IsClosedImmersion (pullback.fst (TauCeti.GrpObj.difference t) i).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (((IsPullback.of_hasPullback (TauCeti.GrpObj.difference t) i).map (Over.forget B)).flip)
      (show IsClosedImmersion i.left from inferInstance)
  have : IsAffine (T ⊗ T).left := inferInstanceAs (IsAffine (pullback T.hom T.hom))
  exact ⟨isAffine_of_isAffineHom (pullback.fst (TauCeti.GrpObj.difference t) i).left, h₁, inferInstance⟩

end Schemes

#print axioms cosetSliceRelation_iff
#print axioms isEquivalenceRelation_cosetSlice
#print axioms isPullback_cosetSliceSnd
#print axioms cosetSliceRelation_affine_etale

end
end GonalityDensity
