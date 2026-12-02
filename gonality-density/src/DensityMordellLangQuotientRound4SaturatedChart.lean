import DensityMordellLangQuotientRound4SliceClassifier
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# A nonempty affine quotient chart for an abelian-subvariety relation
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [CharZero k]

local notation "B" => Spec (CommRingCat.of k)

omit [CharZero k] in
set_option backward.isDefEq.respectTransparency false in
/-- A translate of a test point with image in the action's open range still
has image there. The assertion holds on arbitrary test schemes. -/
theorem coset_actionRange_stable {J C : AbelianVariety k} {T : Over B}
    (i : C.toOver ⟶ J.toOver) [IsMonHom i] (t : T ⟶ J.toOver)
    {U : J.toScheme.Opens}
    (hU : (U : Set J.toScheme) = Set.range (cosetSliceAction i t).left)
    {X : Over B} (a b : X ⟶ J.toOver) (c : X ⟶ C.toOver)
    (hc : a = (c ≫ i) * b) (hb : Set.range b.left ⊆ (U : Set J.toScheme)) :
    Set.range a.left ⊆ (U : Set J.toScheme) := by
  let H := C.toOver
  let A := H ⊗ T
  let S := Over.mk (U.ι ≫ J.toOver.hom)
  let v : S ⟶ J.toOver := Over.homMk U.ι rfl
  let m := cosetSliceAction i t
  let pLeft := IsOpenImmersion.lift U.ι m.left (by rw [U.range_ι, hU])
  have hp : pLeft ≫ U.ι = m.left := IsOpenImmersion.lift_fac _ _ _
  have hSurj : Surjective pLeft := by
    constructor
    intro y
    have hy : y.val ∈ Set.range m.left := by rw [← hU]; exact y.property
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f : A.left ⟶ J.toScheme ↦ f x) hp).trans hx
  let p : A ⟶ S := Over.homMk pLeft (by
    change pLeft ≫ U.ι ≫ J.toOver.hom = A.hom
    rw [← Category.assoc, hp, m.w])
  have hpv : p ≫ v = m := Over.OverMorphism.ext hp
  let bLeft := IsOpenImmersion.lift U.ι b.left (by rw [U.range_ι]; exact hb)
  have hbLeft : bLeft ≫ U.ι = b.left := IsOpenImmersion.lift_fac _ _ _
  let b' : X ⟶ S := Over.homMk bLeft (by
    change bLeft ≫ U.ι ≫ J.toOver.hom = X.hom
    rw [← Category.assoc, hbLeft, b.w])
  have hb' : b' ≫ v = b := Over.OverMorphism.ext hbLeft
  let e := pullback.fst b' p
  let r := pullback.snd b' p
  have hpb := ((IsPullback.of_hasPullback b' p).map (Over.forget B)).flip
  have he : Surjective e.left := MorphismProperty.of_isPullback (P := @Surjective) hpb hSurj
  have hEq : e ≫ b = r ≫ m := by
    rw [← hb', ← hpv, ← Category.assoc, ← Category.assoc, pullback.condition]
  let q := lift ((e ≫ c) * (r ≫ fst H T)) (r ≫ snd H T)
  have hMove : e ≫ a = q ≫ m := by
    rw [hc, MonObj.comp_mul, ← Category.assoc, hEq]
    simp only [m, cosetSliceAction, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, q,
      MonObj.mul_comp, Category.assoc, _root_.mul_assoc]
    rfl
  rintro y ⟨x, rfl⟩
  obtain ⟨w, hw⟩ := e.left.surjective x
  rw [hU]
  refine ⟨q.left w, ?_⟩
  exact (congrArg (fun f : pullback b' p ⟶ J.toOver ↦ f.left w) hMove).symm.trans
    (congrArg a.left hw)

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The subgroup coset quotient of an abelian variety in characteristic zero
has an actual nonempty open chart with an affine classifier. Its projection is
fppf and its relation on all tests is the original closed subgroup. -/
theorem exists_affine_open_cosetClassifier {J C : AbelianVariety k}
    (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left] :
    ∃ (U : J.toScheme.Opens) (Q : Over B)
      (d : Over.mk (U.ι ≫ J.toOver.hom) ⟶ Q),
      Nonempty U ∧ IsAffine Q.left ∧ Flat d.left ∧ Surjective d.left ∧
        LocallyOfFinitePresentation d.left ∧
        (∀ {X : Over B} (a b : X ⟶ J.toOver) (c : X ⟶ C.toOver),
          a = (c ≫ i) * b → Set.range b.left ⊆ (U : Set J.toScheme) →
            Set.range a.left ⊆ (U : Set J.toScheme)) ∧
        ∀ {X : Over B} (a b : X ⟶ Over.mk (U.ι ≫ J.toOver.hom)), a ≫ d = b ≫ d ↔
          ∃ c : X ⟶ C.toOver,
            a ≫ (Over.homMk U.ι rfl : Over.mk (U.ι ≫ J.toOver.hom) ⟶ J.toOver) =
              (c ≫ i) * (b ≫ (Over.homMk U.ι rfl : Over.mk (U.ι ≫ J.toOver.hom) ⟶ J.toOver)) := by
  obtain ⟨X, t, hAff, hInt, _, hEt⟩ := exists_affine_integral_etale_slice i
  obtain ⟨T, Q, j, q, hNonempty, hOpen, _, hQ, _, hFlat, hSurj, hLFP, hCoset⟩ :=
    exists_affine_cosetSliceClassifier i t
  let H := C.toOver
  let t' := j ≫ t
  let A := H ⊗ T
  let a := cosetSliceAction i t'
  have hLift : IsOpenImmersion (𝟙 H ⊗ₘ j).left := morphismProperty_tensorHom_left @IsOpenImmersion _ _
    (by change IsOpenImmersion (𝟙 H.left); infer_instance) hOpen
  have hEt' : Etale a.left := by
    change Etale (cosetSliceAction i (j ≫ t)).left
    rw [cosetSliceAction_comp i t j, Over.comp_left]
    infer_instance
  let U : J.toScheme.Opens := ⟨Set.range a.left, a.left.isOpenMap.isOpen_range⟩
  let S := Over.mk (U.ι ≫ J.toOver.hom)
  let v : S ⟶ J.toOver := Over.homMk U.ι rfl
  let pLeft := IsOpenImmersion.lift U.ι a.left (by rw [U.range_ι]; exact Set.Subset.rfl)
  have hp : pLeft ≫ U.ι = a.left := IsOpenImmersion.lift_fac _ _ _
  let p : A ⟶ S := Over.homMk pLeft (by
    change pLeft ≫ U.ι ≫ J.toOver.hom = A.hom
    rw [← Category.assoc, hp, a.w])
  have hpv : p ≫ v = a := Over.OverMorphism.ext hp
  have hCart : IsPullback (𝟙 A.left) p.left a.left U.ι := by
    apply IsPullback.of_horiz_isIso_mono
    exact ⟨by rw [Category.id_comp]; exact hp.symm⟩
  have hpEt : Etale p.left := MorphismProperty.of_isPullback (P := @Etale) hCart hEt'
  have hpSurj : Surjective p.left := by
    constructor
    intro y
    obtain ⟨x, hx⟩ : ∃ x : A.left, a.left x = y.val := y.property
    refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f : A.left ⟶ J.toScheme ↦ f x) hp).trans hx
  have hvMono : Mono v := Over.mono_of_mono_left v
  have hiMono : Mono i := Over.mono_of_mono_left i
  have : Flat (p ⊗ₘ p).left := morphismProperty_tensorHom_left @Flat p p inferInstance inferInstance
  have : Surjective (p ⊗ₘ p).left := morphismProperty_tensorHom_left @Surjective p p hpSurj hpSurj
  have : LocallyOfFinitePresentation (p ⊗ₘ p).left :=
    morphismProperty_tensorHom_left @LocallyOfFinitePresentation p p inferInstance inferInstance
  have hBC {Y : Over B} (f : Y ⟶ S ⊗ S) : EffectiveEpi (pullback.fst f (p ⊗ₘ p)) := by
    have hpb := ((IsPullback.of_hasPullback f (p ⊗ₘ p)).map (Over.forget B)).flip
    have : Flat (pullback.fst f (p ⊗ₘ p)).left := MorphismProperty.of_isPullback
      (P := @Flat) hpb (show Flat (p ⊗ₘ p).left by infer_instance)
    have : Surjective (pullback.fst f (p ⊗ₘ p)).left := MorphismProperty.of_isPullback
      (P := @Surjective) hpb (show Surjective (p ⊗ₘ p).left by infer_instance)
    have : LocallyOfFinitePresentation (pullback.fst f (p ⊗ₘ p)).left := MorphismProperty.of_isPullback
      (P := @LocallyOfFinitePresentation) hpb (show LocallyOfFinitePresentation (p ⊗ₘ p).left by infer_instance)
    infer_instance
  obtain ⟨d, hd, hRel⟩ := exists_cosetClassifier_of_slice_saturation i t' v p hpv hBC q hCoset
  let w := snd H T
  have hd' : p.left ≫ d.left = w.left ≫ q.left := congrArg Over.Hom.left hd
  have hw : Smooth w.left := inferInstanceAs (Smooth (pullback.snd H.hom T.hom))
  have hwSurj : Surjective w.left := by
    constructor
    intro y
    refine ⟨(cosetSliceUnit (C := H)).left y, ?_⟩
    exact congrArg (fun f : T ⟶ T ↦ f.left y) (lift_snd (1 : T ⟶ H) (𝟙 T))
  have : Flat (p.left ≫ d.left) := by rw [hd']; infer_instance
  have : LocallyOfFinitePresentation (p.left ≫ d.left) := by rw [hd']; infer_instance
  have hdFlat : Flat d.left := Flat.of_comp_surjective p.left d.left
  have hdLFP : LocallyOfFinitePresentation d.left := LocallyOfFinitePresentation.of_comp_surjective p.left d.left
  have hdSurj : Surjective d.left := by
    constructor
    intro y
    obtain ⟨x, hx⟩ := (w.left ≫ q.left).surjective y
    refine ⟨p.left x, ?_⟩
    change (p.left ≫ d.left) x = y
    rwa [hd']
  have hU : Nonempty U := by
    obtain ⟨x⟩ := hNonempty
    exact ⟨⟨a.left ((cosetSliceUnit (C := H)).left x), ⟨_, rfl⟩⟩⟩
  exact ⟨U, Q, d, hU, hQ, hdFlat, hdSurj, hdLFP,
    fun a b c hc hb ↦ coset_actionRange_stable i t' rfl a b c hc hb, hRel⟩

#print axioms coset_actionRange_stable
#print axioms exists_affine_open_cosetClassifier

end
end GonalityDensity
