import DensityMordellLangStabilizerImage
import DensityMordellLangVariedDifference
import DensityMordellLangAbelianPower
import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# Translation stabilizers under finite isogenies

The preimage of a translate downstairs is covered by finitely many
translates upstairs, indexed by the finite geometric kernel.
-/

open CategoryTheory Limits AlgebraicGeometry Set
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] {J A : AbelianVariety k}

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

omit [IsAlgClosed k] in
private theorem finite_kernel_sections (q : J.toOver ⟶ A.toOver) [IsMonHom q]
    [IsFinite q.left] : Finite (IsMonHom.monoidHom q U).ker := by
  let S := q.left ⁻¹' {evaluateSection (1 : U ⟶ A.toOver)}
  have hS : S.Finite := q.left.finite_preimage_singleton _
  have hST : Finite S := hS.to_subtype
  let f (t : (IsMonHom.monoidHom q U).ker) : S :=
    ⟨evaluateSection t.val, by
      change q.left (evaluateSection t.val) = _
      rw [← evaluateSection_comp]
      exact congrArg evaluateSection t.property⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext
    (evaluateSection_injective_of_field J.toOver (congrArg (fun s : S => s.val) h)))

theorem exists_geometric_lift_section_surjective {X Y : Over B} (q : X ⟶ Y)
    [LocallyOfFiniteType q.left] [Surjective q.left] (s : U ⟶ Y) :
    ∃ t : U ⟶ X, t ≫ q = s := by
  have h : evaluateSection s ∈ Set.range q.left := by rw [q.left.surjective.range_eq]; trivial
  obtain ⟨t, ht⟩ := (Scheme.Hom.exists_comp_eq_iff_mem_range q.left s.left).mpr h
  let p : U ⟶ X := Over.homMk t (by rw [← q.w, ← Category.assoc, ht, s.w])
  exact ⟨p, Over.OverMorphism.ext ht⟩

omit [IsAlgClosed k] in
private theorem isClosed_rationalTranslate (a : U ⟶ J.toOver)
    {Z : Set J.toScheme} (hZ : IsClosed Z) : IsClosed (rationalTranslate J a Z) := by
  change IsClosed ((leftTranslation a).hom.left '' Z)
  exact (leftTranslation a).hom.left.homeomorph.isClosedMap _ hZ

omit [IsAlgClosed k] in
private theorem eval_mul_mem_rationalTranslate (a z : U ⟶ J.toOver)
    {Z : Set J.toScheme} (hz : evaluateSection z ∈ Z) :
    evaluateSection (a * z) ∈ rationalTranslate J a Z := by
  refine ⟨evaluateSection z, hz, ?_⟩
  rw [← evaluateSection_comp]
  simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- For a finite surjective homomorphism and an irreducible closed
subvariety, the stabilizer of its image is contained in the image of
its stabilizer. -/
theorem translationStabilizerLocus_image_subset_of_finite_surjective
    (q : J.toOver ⟶ A.toOver) [IsMonHom q] [IsFinite q.left] [Surjective q.left]
    (Z : Set J.toScheme) (hZ : IsClosed Z) (hIrr : IsIrreducible Z) :
    translationStabilizerLocus A (q.left '' Z) ⊆ q.left '' translationStabilizerLocus J Z := by
  let W := q.left '' Z
  let Q : (U ⟶ J.toOver) →* (U ⟶ A.toOver) := IsMonHom.monoidHom q U
  let N := Q.ker
  have hN : Finite N := finite_kernel_sections q
  have hW : IsClosed W := q.left.isClosedMap _ hZ
  have hSW := isClosed_translationStabilizerLocus A W hW
  have hSZ := isClosed_translationStabilizerLocus J Z hZ
  have hClosed : IsClosed (q.left '' translationStabilizerLocus J Z) := q.left.isClosedMap _ hSZ
  change translationStabilizerLocus A W ⊆ _
  rw [← closure_inter_rationalPointSet_eq_of_isAlgClosed A _ hSW]
  apply closure_minimal _ hClosed
  rintro _ ⟨hs, s, rfl⟩
  have hsW : rationalTranslate A s W = W :=
    (eval_mem_translationStabilizerLocus_iff A W hW
      (closure_inter_rationalPointSet_eq_of_isAlgClosed A W hW) s).mp hs
  obtain ⟨t, ht⟩ := exists_geometric_lift_section_surjective q s
  have hQt : Q t = s := ht
  let V (u : N) : Set J.toScheme :=
    (leftTranslation t).hom.left ⁻¹' rationalTranslate J u.val Z
  have hV (u : N) : IsClosed (V u) :=
    (isClosed_rationalTranslate u.val hZ).preimage (leftTranslation t).hom.left.continuous
  have hCover : Z ⊆ ⋃ u, V u := by
    rw [← closure_inter_rationalPointSet_eq_of_isAlgClosed J Z hZ]
    apply closure_minimal _ (isClosed_iUnion_of_finite hV)
    rintro _ ⟨hz, z, rfl⟩
    have hImage : evaluateSection (Q z) ∈ W :=
      ⟨evaluateSection z, hz, (evaluateSection_comp z q).symm⟩
    have hTarget : evaluateSection (Q (t * z)) ∈ W := by
      rw [map_mul, hQt, ← hsW]
      exact eval_mul_mem_rationalTranslate s (Q z) hImage
    obtain ⟨z', hz', hq⟩ := (exists_section_in_closedImage_iff q Z hZ _).mp hTarget
    let u : N := ⟨(t * z) / z', by
      change Q ((t * z) / z') = 1
      rw [map_div, div_eq_one]
      exact hq.symm⟩
    refine mem_iUnion.mpr ⟨u, ?_⟩
    change (leftTranslation t).hom.left (evaluateSection z) ∈ rationalTranslate J u.val Z
    have hEval : (leftTranslation t).hom.left (evaluateSection z) =
        evaluateSection (t * z) := by
      rw [← evaluateSection_comp]
      simp
    have hU : u.val * z' = t * z := div_mul_cancel _ _
    rw [hEval, ← hU]
    exact eval_mul_mem_rationalTranslate u.val z' hz'
  obtain ⟨u, hu⟩ := hIrr.exists_subset_of_subset_iUnion hV hCover
  have hContain : rationalTranslate J t Z ⊆ rationalTranslate J u.val Z :=
    Set.image_subset_iff.mpr hu
  have hTranslate := Set.image_mono (f := (leftTranslation u.val⁻¹).hom.left) hContain
  change rationalTranslate J u.val⁻¹ (rationalTranslate J t Z) ⊆
    rationalTranslate J u.val⁻¹ (rationalTranslate J u.val Z) at hTranslate
  rw [← rationalTranslate_mul_apply, ← rationalTranslate_mul_apply, inv_mul_cancel,
    rationalTranslate_one_apply] at hTranslate
  let a := u.val⁻¹ * t
  have ha := rationalTranslate_eq_of_subset_of_isClosed J Z hZ a hTranslate
  have ha' : evaluateSection a ∈ translationStabilizerLocus J Z :=
    (eval_mem_translationStabilizerLocus_iff J Z hZ
      (closure_inter_rationalPointSet_eq_of_isAlgClosed J Z hZ) a).mpr ha
  have hQa : Q a = s := by
    change Q (u.val⁻¹ * t) = s
    rw [map_mul, map_inv, show Q u.val = 1 from u.property, inv_one, _root_.one_mul, hQt]
  exact ⟨evaluateSection a, ha', by rw [← evaluateSection_comp]; exact congrArg evaluateSection hQa⟩

/-- The finite-stabilizer condition survives every finite surjective
homomorphism, in particular multiplication by a nonzero integer in
characteristic zero. -/
theorem finite_translationStabilizerLocus_image_of_finite_surjective
    (q : J.toOver ⟶ A.toOver) [IsMonHom q] [IsFinite q.left] [Surjective q.left]
    (Z : Set J.toScheme) (hZ : IsClosed Z) (hIrr : IsIrreducible Z)
    (hStab : (translationStabilizerLocus J Z).Finite) :
    (translationStabilizerLocus A (q.left '' Z)).Finite :=
  (hStab.image q.left).subset (translationStabilizerLocus_image_subset_of_finite_surjective q Z hZ hIrr)

omit [IsAlgClosed k] in
/-- The multiplication-by-n map is a group homomorphism. -/
theorem isMonHom_npow_abelianVariety (J : AbelianVariety k) (n : ℕ) :
    IsMonHom ((𝟙 J.toOver) ^ n) := by
  rw [← CommGrp.natCast_hom_hom_hom (CommGrp.mk J.toOver) n]
  infer_instance

omit [IsAlgClosed k] in
/-- An abelian variety has finitely many rational points killed by a
positive integer invertible in its field. -/
theorem finite_abelian_section_torsion (J : AbelianVariety k) (n : ℕ) (hn : IsUnit (n : k)) :
    Finite {s : Additive (U ⟶ J.toOver) // n • s = 0} := by
  let q := (𝟙 J.toOver) ^ n
  have hMon : IsMonHom q := isMonHom_npow_abelianVariety J n
  have hFinite : IsFinite q.left := finite_npow_abelianVariety J n hn
  have hKernel := finite_kernel_sections q
  let j (s : {s : Additive (U ⟶ J.toOver) // n • s = 0}) :
      (IsMonHom.monoidHom q U).ker :=
    ⟨s.val.toMul, by
      change s.val.toMul ≫ (𝟙 J.toOver) ^ n = 1
      rw [MonObj.comp_pow, Category.comp_id]
      exact congrArg Additive.toMul s.property⟩
  refine Finite.of_injective j (fun s t h => ?_)
  apply Subtype.ext
  exact congrArg (fun x : (IsMonHom.monoidHom q U).ker => Additive.ofMul x.val) h

/-- The images of the Rémond factors under the integer weight maps
still have finite geometric stabilizers. -/
theorem finite_translationStabilizerLocus_npow_image
    (J : AbelianVariety k) (n : ℕ) (hn : IsUnit (n : k))
    (Z : Set J.toScheme) (hZ : IsClosed Z) (hIrr : IsIrreducible Z)
    (hStab : (translationStabilizerLocus J Z).Finite) :
    (translationStabilizerLocus J (((𝟙 J.toOver) ^ n).left '' Z)).Finite := by
  have hMon := isMonHom_npow_abelianVariety J n
  have hFinite := finite_npow_abelianVariety J n hn
  have hSurj := surjective_npow_abelianVariety J n hn
  exact finite_translationStabilizerLocus_image_of_finite_surjective _ Z hZ hIrr hStab

end
end GonalityDensity

#print axioms GonalityDensity.translationStabilizerLocus_image_subset_of_finite_surjective
#print axioms GonalityDensity.finite_translationStabilizerLocus_image_of_finite_surjective
#print axioms GonalityDensity.finite_translationStabilizerLocus_npow_image
#print axioms GonalityDensity.finite_abelian_section_torsion
