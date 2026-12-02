import DensityMordellLangDifferenceMorphisms
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Integral

/-!
# Generic finiteness of the abelian difference morphism

The finite stabilizer test yields one finite scheme-theoretic fibre. Properness
then gives a neighbourhood in the scheme-theoretic image over which the
difference morphism is finite and surjective.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

/-- A point of a finite fibre of a proper morphism gives a nonempty open in its
scheme-theoretic image over which it is finite and surjective. -/
theorem exists_finite_surjective_restrict_toImage_of_finite_fibre
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (x : X) (hfibre : (f ⁻¹' {f x}).Finite) :
    ∃ V : f.image.Opens, f.toImage x ∈ V ∧
      IsFinite (f.toImage ∣_ V) ∧ Surjective (f.toImage ∣_ V) := by
  have hProper : IsProper f.toImage := by
    have : IsProper (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
    exact IsProper.of_comp f.toImage f.imageι
  have hClosed : IsClosed (Set.range f) := by
    simpa only [Set.image_univ] using f.isClosedMap Set.univ isClosed_univ
  have : Surjective f.toImage := ⟨f.toImage_surjective_of_isClosed_range hClosed⟩
  have hfibre' : (f.toImage ⁻¹' {f.toImage x}).Finite := by
    apply hfibre.subset
    intro z hz
    have h : f.toImage z = f.toImage x := hz
    change f z = f x
    rw [← f.toImage_imageι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]
  obtain ⟨V, hx, hV⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton
    f.toImage (f.toImage x) hfibre'
  have hsur : Surjective (f.toImage ∣_ V) :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (isPullback_morphismRestrict f.toImage V).flip inferInstance
  exact ⟨V, hx, hV, hsur⟩

variable {k : Type u} [Field k] {J : AbelianVariety k}

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "U" => 𝟙_ (Over B)
local notation "Jpt" => (U ⟶ G)

/-- The abelian difference morphism of a closed subvariety is proper. -/
theorem isProper_abelianDifferenceMorphism
    {X : Over B} (i : X ⟶ G) [IsClosedImmersion i.left] (I : Type u) [Finite I] :
    IsProper (abelianDifferenceMorphism I i).left := by
  have hProperX : IsProper X.hom := by
    rw [← Over.w i]
    infer_instance
  have := Over.isClosedUnderFiniteProducts @IsProper (X := B)
  have : IsProper (∏ᶜ fun _ : I ↦ X).hom :=
    (MorphismProperty.overObj @IsProper).prop_product fun _ ↦ hProperX
  have : IsProper (X ⊗ (∏ᶜ fun _ : I ↦ X)).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : IsProper (∏ᶜ fun _ : I ↦ G).hom :=
    (MorphismProperty.overObj @IsProper).prop_product fun _ ↦
      inferInstanceAs (IsProper J.toOver.hom)
  have : IsProper ((abelianDifferenceMorphism I i).left ≫ (∏ᶜ fun _ : I ↦ G).hom) := by
    rw [Over.w]
    infer_instance
  exact IsProper.of_comp _ ((∏ᶜ fun _ : I ↦ G).hom)

/-- A rational section with its underlying point in the range of a closed immersion
factors through that immersion. -/
theorem exists_section_factoring_closedImmersion {X Y : Over B}
    (i : X ⟶ Y) [IsClosedImmersion i.left] (s : U ⟶ Y)
    (hs : evaluateSection s ∈ Set.range i.left) : ∃ a : U ⟶ X, a ≫ i = s := by
  have h : Subsingleton (U).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have hred : IsReduced (U).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have hrange : Set.range s.left ⊆ Set.range i.left := by
    rintro _ ⟨x, rfl⟩
    have hx : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    simpa only [hx, evaluateSection] using hs
  obtain ⟨a, ha, _⟩ := existsUnique_lift_closedImmersion_of_range_subset s.left i.left hrange
  let t : U ⟶ X := Over.homMk a (by
    rw [← Over.w i, ← Category.assoc, ha, Over.w s])
  exact ⟨t, Over.OverMorphism.ext ha⟩

private theorem abelianDifferenceMorphism_lift
    {X : Over B} (i : X ⟶ G) [IsClosedImmersion i.left]
    (x : U ⟶ X) (I : Type u) [Finite I] (z : I → Jpt)
    (hz : ∀ j, evaluateSection (z j) ∈ Set.range i.left) :
    ∃ s : U ⟶ X ⊗ (∏ᶜ fun _ : I ↦ X),
      s ≫ abelianDifferenceMorphism I i = Pi.lift fun j ↦ z j / (x ≫ i) := by
  choose lift hlift using fun j ↦
    exists_section_factoring_closedImmersion i (z j) (hz j)
  refine ⟨CartesianMonoidalCategory.lift x (Pi.lift lift), ?_⟩
  apply Pi.hom_ext
  intro j
  simp [abelianDifferenceMorphism, GrpObj.comp_div, hlift]

/-- A finite scheme-theoretic fibre at a difference of rational points yields
an open of the scheme-theoretic image containing that difference over which the
morphism is finite and surjective. -/
theorem finite_open_abelianDifference_of_isFinite_fibre
    {X : Over B} (i : X ⟶ G) [IsClosedImmersion i.left]
    (x : U ⟶ X) (S : Finset {z : Jpt // evaluateSection z ∈ Set.range i.left})
    (hS : let v : U ⟶ (∏ᶜ fun _ : ↥S ↦ G) := Pi.lift fun z ↦ z.val.val / (x ≫ i)
      IsFinite (pullback (abelianDifferenceMorphism ↥S i) v).hom) :
    let v : U ⟶ (∏ᶜ fun _ : ↥S ↦ G) := Pi.lift fun z ↦ z.val.val / (x ≫ i)
    let d := (abelianDifferenceMorphism ↥S i).left
    ∃ y : d.image, d.imageι y = evaluateSection v ∧
      ∃ V : d.image.Opens, y ∈ V ∧ IsFinite (d.toImage ∣_ V) ∧ Surjective (d.toImage ∣_ V) := by
  let v : U ⟶ (∏ᶜ fun _ : ↥S ↦ G) := Pi.lift fun z ↦ z.val.val / (x ≫ i)
  let d := abelianDifferenceMorphism ↥S i
  let F := pullback d v
  let p : F ⟶ X ⊗ (∏ᶜ fun _ : ↥S ↦ X) := pullback.fst d v
  have hFin : IsFinite F.hom := hS
  have : Finite F.left := Finite.of_finite_univ
    ((F.hom.finite_preimage_singleton (IsLocalRing.closedPoint k)).subset
      fun y _ ↦ Subsingleton.elim (F.hom y) _)
  have ht : Subsingleton (U).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have hn : Nonempty (U).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have hcart := (IsPullback.of_hasPullback d v).map (Over.forget B)
  have hRange : Set.range p.left = d.left ⁻¹' Set.range v.left :=
    Scheme.Pullback.range_fst_of_isPullback hcart
  have hRangeV : Set.range v.left = {evaluateSection v} := by
    rw [Set.range_eq_singleton_iff]
    intro t
    exact congrArg v.left (Subsingleton.elim _ _)
  have hfibre : (d.left ⁻¹' {evaluateSection v}).Finite := by
    rw [← hRangeV, ← hRange]
    exact Set.finite_range _
  have : IsProper d.left := isProper_abelianDifferenceMorphism i ↥S
  obtain ⟨s, hs⟩ := abelianDifferenceMorphism_lift i x ↥S
    (fun z ↦ z.val.val) (fun z ↦ z.val.property)
  have hx : d.left (evaluateSection s) = evaluateSection v := by
    rw [← evaluateSection_comp, hs]
  have h' : (d.left ⁻¹' {d.left (evaluateSection s)}).Finite := by rwa [hx]
  obtain ⟨V, hy, hV, hsur⟩ :=
    exists_finite_surjective_restrict_toImage_of_finite_fibre d.left (evaluateSection s) h'
  refine ⟨d.left.toImage (evaluateSection s), ?_, V, hy, hV, hsur⟩
  change (d.left.toImage ≫ d.left.imageι) (evaluateSection s) = _
  rw [d.left.toImage_imageι, hx]


/-- Finite geometric translation stabilizer gives a finite, surjective open
restriction of the difference morphism over an algebraically closed field. -/
theorem exists_finite_open_abelianDifference [IsAlgClosed k]
    {X : Over B} (i : X ⟶ G) [IsClosedImmersion i.left]
    (x : U ⟶ X) (hFinite : Finite (rationalTranslationStabilizer J (Set.range i.left))) :
    ∃ S : Finset {z : Jpt // evaluateSection z ∈ Set.range i.left},
      let v : U ⟶ (∏ᶜ fun _ : ↥S ↦ G) :=
        Pi.lift fun z ↦ z.val.val / (x ≫ i)
      let d := (abelianDifferenceMorphism ↥S i).left
      ∃ y : d.image, d.imageι y = evaluateSection v ∧
        ∃ V : d.image.Opens, y ∈ V ∧ IsFinite (d.toImage ∣_ V) ∧ Surjective (d.toImage ∣_ V) := by
  obtain ⟨S, hS⟩ := exists_finite_geometric_abelianDifferenceFibre i x hFinite
  exact ⟨S, finite_open_abelianDifference_of_isFinite_fibre i x S hS⟩

private theorem irreducibleSpace_tensor_product
    (X : Over B) [GeometricallyIrreducible X.hom] [UniversallyOpen X.hom]
    (I : Type u) [Finite I] :
    IrreducibleSpace (X ⊗ (∏ᶜ fun _ : I ↦ X)).left := by
  let P : MorphismProperty Scheme.{u} := @GeometricallyIrreducible ⊓ @UniversallyOpen
  have : P.IsMultiplicative := {
    id_mem := fun S ↦ by
      change GeometricallyIrreducible (𝟙 S) ∧ UniversallyOpen (𝟙 S)
      have : GeometricallyIntegral (𝟙 S) := geometricallyIntegral_of_isIso _
      exact ⟨inferInstance, inferInstance⟩
    comp_mem := fun f g hf hg ↦ by
      change GeometricallyIrreducible f ∧ UniversallyOpen f at hf
      change GeometricallyIrreducible g ∧ UniversallyOpen g at hg
      change GeometricallyIrreducible (f ≫ g) ∧ UniversallyOpen (f ≫ g)
      have hf' : GeometricallyIrreducible f := hf.1
      have hfo : UniversallyOpen f := hf.2
      have hg' : GeometricallyIrreducible g := hg.1
      have hgo : UniversallyOpen g := hg.2
      exact ⟨GeometricallyIrreducible.comp f g, inferInstance⟩ }
  have : P.IsStableUnderBaseChange :=
    { of_isPullback := fun hp hf ↦
        ⟨MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) hp hf.1,
          MorphismProperty.of_isPullback (P := @UniversallyOpen) hp hf.2⟩ }
  have hX : P X.hom := ⟨inferInstance, inferInstance⟩
  have := Over.isClosedUnderFiniteProducts P (X := B)
  have hProd : P (∏ᶜ fun _ : I ↦ X).hom :=
    (MorphismProperty.overObj P).prop_product fun _ ↦ hX
  have hP : P (X ⊗ (∏ᶜ fun _ : I ↦ X)).hom := by
    rw [Over.tensorObj_hom]
    exact P.comp_mem _ _ (P.pullback_fst _ _ hProd) hX
  have : GeometricallyIrreducible (X ⊗ (∏ᶜ fun _ : I ↦ X)).hom := hP.1
  exact GeometricallyIrreducible.irreducibleSpace_of_subsingleton
    (X ⊗ (∏ᶜ fun _ : I ↦ X)).hom

/-- A nonempty open in the difference image and its preimage are dense when
the original subvariety is geometrically irreducible. -/
theorem dense_abelianDifference_open_of_mem
    {X : Over B} [GeometricallyIrreducible X.hom]
    (i : X ⟶ G) [IsClosedImmersion i.left] (I : Type u) [Finite I]
    (V : (abelianDifferenceMorphism I i).left.image.Opens)
    {y : (abelianDifferenceMorphism I i).left.image} (hy : y ∈ V) :
    Dense (V : Set (abelianDifferenceMorphism I i).left.image) ∧
      Dense ((abelianDifferenceMorphism I i).left.toImage ⁻¹' V) := by
  let d := (abelianDifferenceMorphism I i).left
  have : IsProper X.hom := by
    rw [← Over.w i]
    infer_instance
  have : UniversallyOpen X.hom := inferInstance
  have : IrreducibleSpace (X ⊗ (∏ᶜ fun _ : I ↦ X)).left :=
    irreducibleSpace_tensor_product X I
  have : IsProper d := isProper_abelianDifferenceMorphism i I
  have : IrreducibleSpace d.image := inferInstance
  have hClosed : IsClosed (Set.range d) := by
    simpa only [Set.image_univ] using d.isClosedMap Set.univ isClosed_univ
  obtain ⟨z, hz⟩ := d.toImage_surjective_of_isClosed_range hClosed y
  exact ⟨V.isOpen.dense ⟨y, hy⟩,
    (V.isOpen.preimage d.toImage.continuous).dense ⟨z, by
      change d.toImage z ∈ V
      rw [hz]
      exact hy⟩⟩

/-- For a geometrically irreducible closed subvariety with finite geometric
stabilizer, the abelian difference morphism is finite and surjective over
a dense open in its scheme-theoretic image, with dense inverse image. -/
theorem exists_finite_dense_open_abelianDifference [IsAlgClosed k]
    {X : Over B} [GeometricallyIrreducible X.hom]
    (i : X ⟶ G) [IsClosedImmersion i.left]
    (x : U ⟶ X) (hFinite : Finite (rationalTranslationStabilizer J (Set.range i.left))) :
    ∃ S : Finset {z : Jpt // evaluateSection z ∈ Set.range i.left},
      let d := (abelianDifferenceMorphism ↥S i).left
      ∃ V : d.image.Opens, Dense (V : Set d.image) ∧
        Dense (d.toImage ⁻¹' (V : Set d.image)) ∧
        IsFinite (d.toImage ∣_ V) ∧ Surjective (d.toImage ∣_ V) := by
  obtain ⟨S, y, _, V, hy, hV, hSurj⟩ := exists_finite_open_abelianDifference i x hFinite
  exact ⟨S, V, (dense_abelianDifference_open_of_mem i ↥S V hy).1,
    (dense_abelianDifference_open_of_mem i ↥S V hy).2, hV, hSurj⟩

end

end GonalityDensity

#print axioms GonalityDensity.exists_finite_surjective_restrict_toImage_of_finite_fibre
#print axioms GonalityDensity.exists_finite_open_abelianDifference
#print axioms GonalityDensity.exists_finite_dense_open_abelianDifference
