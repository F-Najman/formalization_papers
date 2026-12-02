import DensityMordellLangStabilizer
import TauCeti.CategoryTheory.Limits.MorphismProperty
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# A difference morphism with a finite rational fibre

The difference morphism for a closed subscheme of an abelian variety uses
one base coordinate and a finite product of further coordinates. The
finite stabilizer test produces an actual fibre with finitely many rational
sections when the translation stabilizer is finite.
-/

set_option maxHeartbeats 1000000

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {J : AbelianVariety k}

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "U" => 𝟙_ (Over B)
local notation "Jpt" => (U ⟶ G)

/-- The difference morphism sends a base coordinate and a tuple to the
differences of the tuple coordinates with the base coordinate. -/
def abelianDifferenceMorphism {k : Type u} [Field k] {J : AbelianVariety k}
    (I : Type u) [Finite I] {X : Over (Spec (CommRingCat.of k))} (i : X ⟶ J.toOver) :
    X ⊗ (∏ᶜ fun _ : I ↦ X) ⟶ (∏ᶜ fun _ : I ↦ J.toOver) :=
  Pi.lift fun z ↦
    (snd X (∏ᶜ fun _ : I ↦ X) ≫ Pi.π (fun _ : I ↦ X) z ≫ i) /
      (fst X (∏ᶜ fun _ : I ↦ X) ≫ i)

private theorem comp_abelianDifferenceMorphism_π {k : Type u} [Field k]
    {J : AbelianVariety k} (I : Type u) [Finite I]
    {X V : Over (Spec (CommRingCat.of k))} (i : X ⟶ J.toOver)
    (s : V ⟶ X ⊗ (∏ᶜ fun _ : I ↦ X)) (z : I) :
    s ≫ abelianDifferenceMorphism I i ≫ Pi.π (fun _ : I ↦ J.toOver) z =
      (s ≫ snd _ _ ≫ Pi.π (fun _ : I ↦ X) z ≫ i) / (s ≫ fst _ _ ≫ i) := by
  rw [abelianDifferenceMorphism, Pi.lift_comp_π, GrpObj.comp_div]


set_option backward.isDefEq.respectTransparency false in
/-- A finite rational translation stabilizer gives an actual fibre of a
difference morphism with finitely many rational sections. -/
theorem exists_finite_rationalSections_abelianDifferenceFibre
    {X : Over B} (i : X ⟶ G) [IsClosedImmersion i.left]
    (hDense : closure (Set.range i.left ∩ rationalPointSet G) = Set.range i.left)
    (x : U ⟶ X) (hFinite : Finite (rationalTranslationStabilizer J (Set.range i.left))) :
    ∃ S : Finset {z : Jpt // evaluateSection z ∈ Set.range i.left},
      let v : U ⟶ ∏ᶜ fun _ : ↥S ↦ G :=
        Pi.lift fun z ↦ z.val.val / (x ≫ i)
      Finite (U ⟶ pullback (abelianDifferenceMorphism ↥S i) v) := by
  let Z := Set.range i.left
  let b := x ≫ i
  have hb : evaluateSection b ∈ Z := by
    rw [evaluateSection_comp]
    exact Set.mem_range_self _
  obtain ⟨S, ⟨e⟩⟩ := exists_rational_differenceFibre_equiv_translationStabilizer
    J Z i.left.isClosedEmbedding.isClosed_range hDense b hb
  let d := abelianDifferenceMorphism ↥S i
  let v : U ⟶ ∏ᶜ fun _ : ↥S ↦ G := Pi.lift fun z ↦ z.val.val / b
  let F := pullback d v
  let p : F ⟶ X ⊗ (∏ᶜ fun _ : ↥S ↦ X) := pullback.fst d v
  have hp (s : U ⟶ F) : (s ≫ p) ≫ d = v := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hu : s ≫ pullback.snd d v = 𝟙 U := by
      exact toUnit_unique _ _
    rw [hu, Category.id_comp]
  let x₀ (s : U ⟶ F) : U ⟶ X := s ≫ p ≫ fst _ _
  let xy (s : U ⟶ F) (z : ↥S) : U ⟶ X := s ≫ p ≫ snd _ _ ≫ Pi.π _ z
  let data (s : U ⟶ F) :
      {a : Jpt × (↥S → Jpt) //
        evaluateSection a.1 ∈ Z ∧ (∀ z : ↥S, evaluateSection (a.2 z) ∈ Z) ∧
          ∀ z : ↥S, a.2 z / a.1 = z.val.val / b} :=
    ⟨⟨x₀ s ≫ i, fun z ↦ xy s z ≫ i⟩,
      by rw [evaluateSection_comp]; exact Set.mem_range_self _,
      by intro z; rw [evaluateSection_comp]; exact Set.mem_range_self _,
      by
        intro z
        have h := congrArg (fun u ↦ u ≫ Pi.π (fun _ : ↥S ↦ G) z) (hp s)
        rw [Category.assoc, comp_abelianDifferenceMorphism_π, show v = Pi.lift _ from rfl,
          Pi.lift_comp_π] at h
        simpa only [x₀, xy, Category.assoc] using h⟩
  have hi : Mono i := Over.mono_of_mono_left i
  refine ⟨S, Finite.of_injective (e ∘ data) (e.injective.comp ?_)⟩
  intro s t hst
  have hst₀ := congrArg (fun a ↦ a.val.1) hst
  have hsty := congrArg (fun a ↦ a.val.2) hst
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono i).mp
      simpa only [data, x₀, Category.assoc] using hst₀
    · apply Pi.hom_ext
      intro z
      apply (cancel_mono i).mp
      simpa only [data, xy, Category.assoc] using congrFun hsty z
  · exact toUnit_unique _ _


private theorem isFinite_proper_of_finite_rationalSections [IsAlgClosed k]
    (X : Over B) [IsProper X.hom] [Finite (U ⟶ X)] : IsFinite X.hom := by
  let e := pointEquivClosedPoint X.hom
  let s (z : closedPoints X.left) : U ⟶ X :=
    Over.homMk (e.symm z).val (e.symm z).property
  have hinj : Function.Injective s := by
    intro x y h
    apply e.symm.injective
    apply Subtype.ext
    exact congrArg Over.Hom.left h
  have : Finite (closedPoints X.left) := Finite.of_injective s hinj
  have hf : (closedPoints X.left).Finite := Set.toFinite _
  have hClosed : IsClosed (closedPoints X.left) := by
    have he : closedPoints X.left = ⋃ z ∈ closedPoints X.left, ({z} : Set X.left) := by
      ext x
      simp
    rw [he]
    exact hf.isClosed_biUnion fun _ hz ↦ hz
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hAll : closedPoints X.left = Set.univ := by
    rw [← hClosed.closure_eq]
    simpa only [Set.univ_inter, closure_univ] using
      (JacobsonSpace.closure_inter_closedPoints_eq_closure (X := X.left)
        (S := Set.univ) isClosed_univ.isLocallyClosed)
  have : Finite X.left := Finite.of_finite_univ (hAll ▸ hf)
  have : LocallyQuasiFinite X.hom :=
    locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun _ ↦ Set.toFinite _
  exact IsFinite.of_isProper_of_locallyQuasiFinite X.hom

/-- A proper scheme over an algebraically closed field is finite when
it has finitely many rational sections. -/
theorem finite_of_proper_and_finite_geometric_sections [IsAlgClosed k]
    (X : Over B) [IsProper X.hom] [Finite (U ⟶ X)] : IsFinite X.hom :=
  isFinite_proper_of_finite_rationalSections X

/-- Over an algebraically closed field, the difference morphism with a finite
translation stabilizer has a scheme-theoretic fibre finite over the field. -/
theorem exists_finite_geometric_abelianDifferenceFibre [IsAlgClosed k]
    {X : Over B} (i : X ⟶ G) [IsClosedImmersion i.left]
    (x : U ⟶ X) (hFinite : Finite (rationalTranslationStabilizer J (Set.range i.left))) :
    ∃ S : Finset {z : Jpt // evaluateSection z ∈ Set.range i.left},
      let v : U ⟶ (∏ᶜ fun _ : ↥S ↦ G) :=
        Pi.lift fun z ↦ z.val.val / (x ≫ i)
      IsFinite (pullback (abelianDifferenceMorphism ↥S i) v).hom := by
  have hDense := closure_inter_rationalPointSet_eq_of_isAlgClosed J (Set.range i.left)
    i.left.isClosedEmbedding.isClosed_range
  obtain ⟨S, hs⟩ := exists_finite_rationalSections_abelianDifferenceFibre i hDense x hFinite
  let d := abelianDifferenceMorphism ↥S i
  let v : U ⟶ (∏ᶜ fun _ : ↥S ↦ G) := Pi.lift fun z ↦ z.val.val / (x ≫ i)
  let F := pullback d v
  let p := pullback.fst d v
  have hProperX : IsProper X.hom := by
    rw [← Over.w i]
    infer_instance
  have := Over.isClosedUnderFiniteProducts @IsProper (X := B)
  have : IsProper (∏ᶜ fun _ : ↥S ↦ X).hom :=
    (MorphismProperty.overObj @IsProper).prop_product fun _ ↦ hProperX
  have : IsProper (X ⊗ (∏ᶜ fun _ : ↥S ↦ X)).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : IsProper (∏ᶜ fun _ : ↥S ↦ G).hom :=
    (MorphismProperty.overObj @IsProper).prop_product fun _ ↦
      inferInstanceAs (IsProper J.toOver.hom)
  have : Subsingleton (U).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have hV : IsClosedImmersion v.left :=
    isClosedImmersion_of_comp_eq_id _ _ (v.w.trans Over.tensorUnit_hom)
  have hcart := (IsPullback.of_hasPullback d v).map (Over.forget B)
  have : IsClosedImmersion p.left := MorphismProperty.of_isPullback hcart.flip hV
  have : IsProper F.hom := by
    rw [← Over.w p]
    infer_instance
  have : Finite (U ⟶ F) := hs
  exact ⟨S, isFinite_proper_of_finite_rationalSections F⟩

end

end GonalityDensity

#print axioms GonalityDensity.exists_finite_rationalSections_abelianDifferenceFibre

#print axioms GonalityDensity.exists_finite_geometric_abelianDifferenceFibre
