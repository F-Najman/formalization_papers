import DensityMordellLangArithmetic
import DensityMordellLangIrreducible
import DensityMordellLangGroundFieldDifference

/-!
# Reducing arithmetic Mordell–Lang to the case of finite stabilizer

The quotient argument separates two inputs. Arithmetic non-density is needed
only for nonsingleton closed irreducible subsets with finite geometric
stabilizer. The geometric input is a group quotient that preserves saturation
of the original subset and has image with finite geometric stabilizer.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

private theorem evaluateSection_injective_overField (X : Over B) :
    Function.Injective (evaluateSection (P := X)) := by
  intro s t hs
  apply Over.OverMorphism.ext
  have hs₀ : s.left ≫ X.hom = 𝟙 B := s.w.trans Over.tensorUnit_hom
  have ht₀ : t.left ≫ X.hom = 𝟙 B := t.w.trans Over.tensorUnit_hom
  have hpoint : (𝟙 B) (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint k :=
    Subsingleton.elim _ _
  have h := (comp_eq_comp_iff_of_section hs₀ ht₀ (𝟙 B) (IsLocalRing.closedPoint k)).mpr
    (by simpa only [hpoint, evaluateSection] using hs)
  simpa only [Category.id_comp] using h

/-- A subset whose projection is a singleton and which is saturated on rational
points is an actual abelian translate if it is irreducible and rationally
dense. The subgroup used in the proof is the kernel on rational sections. -/
theorem exists_rationalAbelianCoset_of_subsingleton_projection [PerfectField k]
    {J A : AbelianVariety k} (q : J.toOver ⟶ A.toOver) [IsMonHom q]
    (Z : Set J.toScheme) (_hZ : IsClosed Z) (hIrr : IsIrreducible Z)
    (hDense : closure (Z ∩ rationalPointSet J.toOver) = Z)
    (hSat : ∀ s : U ⟶ J.toOver, q.left (evaluateSection s) ∈ q.left '' Z →
      evaluateSection s ∈ Z)
    (hSingleton : (q.left '' Z).Subsingleton) :
    ∃ c : RationalAbelianCoset J, Set.range c.embedding.left = Z := by
  have hne : (Z ∩ rationalPointSet J.toOver).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hDense
    exact hIrr.nonempty.ne_empty hDense.symm
  obtain ⟨_, hZb, b, rfl⟩ := hne
  let p : (U ⟶ J.toOver) →* (U ⟶ A.toOver) := IsMonHom.monoidHom q U
  let H := p.ker
  have hCoset : Z ∩ rationalPointSet J.toOver =
      (fun s ↦ evaluateSection (b * s)) '' (H : Set _) := by
    ext w
    constructor
    · rintro ⟨hw, s, rfl⟩
      have hps : p s = p b := by
        apply evaluateSection_injective_overField A.toOver
        change evaluateSection (s ≫ q) = evaluateSection (b ≫ q)
        rw [evaluateSection_comp, evaluateSection_comp]
        exact hSingleton ⟨_, hw, rfl⟩ ⟨_, hZb, rfl⟩
      refine ⟨b⁻¹ * s, ?_, by simp [evaluateSection]⟩
      change p (b⁻¹ * s) = 1
      rw [map_mul, map_inv, hps, inv_mul_cancel]
    · rintro ⟨s, hs, rfl⟩
      have hs' : p s = 1 := hs
      have hb : p (b * s) = p b := by rw [map_mul, hs', _root_.mul_one]
      refine ⟨hSat _ ?_, ⟨b * s, rfl⟩⟩
      refine ⟨evaluateSection b, hZb, ?_⟩
      simpa only [p, IsMonHom.monoidHom_apply, evaluateSection_comp]
        using (congrArg evaluateSection hb).symm
  obtain ⟨n, c, hc⟩ := exists_abelianCosets_closure_rationalCoset J H b
  rw [← hCoset, hDense] at hc
  have hclosed (i : Fin n) : IsClosed (Set.range (c i).embedding.left) :=
    (c i).embedding.left.isClosedEmbedding.isClosed_range
  obtain ⟨i, hi⟩ := hIrr.exists_subset_of_subset_iUnion hclosed hc.ge
  exact ⟨c i, (hc ▸ Set.subset_iUnion (fun j ↦ Set.range (c j).embedding.left) i).antisymm hi⟩

variable (k) {L : Type u} [Field L] [Algebra k L]

/-- The non-density input from arithmetic, restricted to subvarieties with
finite geometric translation stabilizer. -/
def MordellLangFiniteStabilizerNonDensity : Prop :=
  ∀ (J : AbelianVariety k) (Z : Set J.toScheme),
    IsClosed Z → IsIrreducible Z → ¬ Z.Subsingleton →
    (translationStabilizerLocus (J.baseChange L)
      (abelianBaseChangeProjection (L := L) J ⁻¹' Z)).Finite →
    closure (Z ∩ rationalPointSet J.toOver) ≠ Z

/-- A stabilizer quotient sufficient for the reduction. Only saturation on
ground-field rational sections is required for lifting the coset conclusion. -/
def MordellLangStabilizerQuotient : Prop :=
  ∀ (J : AbelianVariety k) (Z : Set J.toScheme),
    IsClosed Z → IsIrreducible Z →
    closure (Z ∩ rationalPointSet J.toOver) = Z →
    ¬ (translationStabilizerLocus (J.baseChange L)
      (abelianBaseChangeProjection (L := L) J ⁻¹' Z)).Finite →
    ∃ (A : AbelianVariety k) (q : J.toOver ⟶ A.toOver) (_ : IsMonHom q),
      (∀ s : U ⟶ J.toOver, q.left (evaluateSection s) ∈ q.left '' Z →
        evaluateSection s ∈ Z) ∧
      (translationStabilizerLocus (A.baseChange L)
        (abelianBaseChangeProjection (L := L) A ⁻¹' (q.left '' Z))).Finite

variable {k}

/-- The finite-stabilizer non-density theorem together with the stabilizer
quotient gives the arithmetic coset cover needed by the Picard argument. -/
theorem mordellLangRationalCosetCover_of_finiteStabilizerNonDensity
    [PerfectField k] (hNonDensity : MordellLangFiniteStabilizerNonDensity (L := L) k)
    (hQuotient : MordellLangStabilizerQuotient (L := L) k) (J : AbelianVariety k) :
    MordellLangRationalCosetCover J := by
  apply (mordellLangRationalCosetCover_iff_irreducibleCriterion J).mpr
  intro Z hZ hIrr hDense
  by_cases hFin : (translationStabilizerLocus (J.baseChange L)
    (abelianBaseChangeProjection (L := L) J ⁻¹' Z)).Finite
  · have hs : Z.Subsingleton := Classical.not_not.mp fun h ↦
      hNonDensity J Z hZ hIrr h hFin hDense
    apply exists_rationalAbelianCoset_of_subsingleton_projection (𝟙 J.toOver) Z hZ hIrr hDense
    · intro s hs
      simpa [Over.id_left] using hs
    · simpa [Over.id_left] using hs
  obtain ⟨A, q, hMon, hSat, hFinite⟩ := hQuotient J Z hZ hIrr hDense hFin
  have hProper : IsProper q.left := by
    have : IsProper (q.left ≫ A.toOver.hom) := by rw [Over.w]; infer_instance
    exact IsProper.of_comp _ A.toOver.hom
  let W := q.left '' Z
  have hWClosed : IsClosed W := q.left.isClosedMap _ hZ
  have hWIrr : IsIrreducible W := hIrr.image _ q.left.continuous.continuousOn
  have hWDense : closure (W ∩ rationalPointSet A.toOver) = W := by
    apply (closure_minimal Set.inter_subset_left hWClosed).antisymm
    calc
      W = q.left '' closure (Z ∩ rationalPointSet J.toOver) :=
        congrArg (fun S : Set J.toScheme ↦ q.left '' S) hDense.symm
      _ = closure (q.left '' (Z ∩ rationalPointSet J.toOver)) :=
        (q.left.isClosedMap.closure_image_eq_of_continuous q.left.continuous _).symm
      _ ⊆ closure (W ∩ rationalPointSet A.toOver) := by
        apply closure_mono
        rintro _ ⟨z, ⟨hz, s, rfl⟩, rfl⟩
        exact ⟨⟨_, hz, rfl⟩, s ≫ q, rfl⟩
  have hSingleton : W.Subsingleton := Classical.not_not.mp fun h ↦
    hNonDensity A W hWClosed hWIrr h hFinite hWDense
  exact exists_rationalAbelianCoset_of_subsingleton_projection q Z hZ hIrr hDense hSat hSingleton

/-- The geometric quotient input in terms of its kernel on geometric points.
The image is required to have finite geometric translation stabilizer. -/
def MordellLangGeometricStabilizerQuotient (k : Type u) [Field k]
    {L : Type u} [Field L] [Algebra k L] : Prop :=
  ∀ (J : AbelianVariety k) (Z : Set J.toScheme),
    IsClosed Z → IsIrreducible Z →
    closure (Z ∩ rationalPointSet J.toOver) = Z →
    ¬ (translationStabilizerLocus (J.baseChange L)
      (abelianBaseChangeProjection (L := L) J ⁻¹' Z)).Finite →
    ∃ (A : AbelianVariety k) (q : J.toOver ⟶ A.toOver) (_ : IsMonHom q),
      (∀ t : 𝟙_ (Over (Spec (CommRingCat.of L))) ⟶ (J.baseChange L).toOver,
        GroupScheme.baseChangePointMulEquiv (Spec.algebraMap k L) (Grp.mk J.toOver)
          (𝟙_ (Over (Spec (CommRingCat.of L)))) t ≫ q = 1 →
        t ∈ rationalTranslationStabilizer (J.baseChange L)
          (abelianBaseChangeProjection (L := L) J ⁻¹' Z)) ∧
      (translationStabilizerLocus (A.baseChange L)
        (abelianBaseChangeProjection (L := L) A ⁻¹' (q.left '' Z))).Finite

/-- Kernel containment over the algebraic closure gives the rational saturation
needed for the arithmetic coset-cover reduction. -/
theorem mordellLangRationalCosetCover_of_geometricStabilizerQuotient [PerfectField k]
    [IsAlgClosed L] (hNonDensity : MordellLangFiniteStabilizerNonDensity (L := L) k)
    (hQuotient : MordellLangGeometricStabilizerQuotient (L := L) k) (J : AbelianVariety k) :
    MordellLangRationalCosetCover J := by
  apply mordellLangRationalCosetCover_of_finiteStabilizerNonDensity hNonDensity _ J
  intro A Z hZ hIrr hDense hInfinite
  obtain ⟨C, q, hMon, hKernel, hFinite⟩ := hQuotient A Z hZ hIrr hDense hInfinite
  exact ⟨C, q, hMon, rational_closedImage_saturation_of_geometric_kernel_le q Z hZ hKernel, hFinite⟩

end
end GonalityDensity

#print axioms GonalityDensity.exists_rationalAbelianCoset_of_subsingleton_projection
#print axioms GonalityDensity.mordellLangRationalCosetCover_of_finiteStabilizerNonDensity

#print axioms GonalityDensity.mordellLangRationalCosetCover_of_geometricStabilizerQuotient
