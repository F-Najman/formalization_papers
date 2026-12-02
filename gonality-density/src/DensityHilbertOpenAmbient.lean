import DensityHilbertClosedAmbient
import DensityHilbertOpenSupport

/-!
# Open ambient subschemes in the finite flat Hilbert functor

For a separated ambient scheme, a finite family in an open subscheme extends as a closed
subscheme of the ambient scheme. This identifies Hilbert families in the open with the
families supported there on every test scheme.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {X Y S : Scheme.{u}} (f : Y ⟶ S) (i : X ⟶ Y) [IsOpenImmersion i] (d : ℕ)

instance (T : Over S) : IsOpenImmersion (hilbertAmbientMap f i T) :=
  MorphismProperty.of_isPullback (isPullback_hilbertAmbientMap f i T).flip inferInstance

/-- The subfunctor of finite Hilbert families supported in the open ambient subscheme. -/
def finiteFlatHilbertSupportedSubfunctor :
    Subfunctor (finiteFlatHilbertSubfunctor f d).toFunctor where
  obj T := {Z | Set.range (Z.val.subschemeι ≫ pullback.snd T.unop.hom f) ⊆ Set.range i}
  map {T T'} g Z h := by
    let q := ((Over.pullback f).map g.unop).left
    let I := Z.val
    let r := Scheme.IdealSheafData.subschemeMap (I.comap q) I q (I.le_map_comap q)
    have hr : r ≫ I.subschemeι ≫ pullback.snd T.unop.hom f =
        (I.comap q).subschemeι ≫ pullback.snd T'.unop.hom f := by simp [r, q]
    change Set.range ((I.comap q).subschemeι ≫ pullback.snd T'.unop.hom f) ⊆ Set.range i
    rw [← hr]
    rintro _ ⟨x, rfl⟩
    exact h ⟨r x, rfl⟩

private abbrev HilbertCondition {P T : Scheme.{u}} (p : P ⟶ T) (d : ℕ) :=
  IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ p.finrank = fun _ ↦ d

private theorem hilbertCondition_of_comp_iso {P Q T : Scheme.{u}} {p : Q ⟶ T} {q : P ⟶ T}
    (e : P ⟶ Q) [IsIso e] (he : e ≫ p = q) (hq : HilbertCondition q d) :
    HilbertCondition p d := by
  rw [← he] at hq
  obtain ⟨hfin, hflat, hfp, hr⟩ := hq
  have hf : IsFinite p :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite) e p).mp hfin
  have : Flat p :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @Flat) e p).mp hflat
  have hp : LocallyOfFinitePresentation p :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @LocallyOfFinitePresentation) e p).mp hfp
  exact ⟨hf, ‹Flat p›, hp, (Scheme.Hom.finrank_comp_left_of_isIso e p).symm.trans hr⟩

omit [IsOpenImmersion i] in
private theorem ambientOpenMap_range_iff (T : Over S) {D : Scheme.{u}}
    (a : D ⟶ pullback T.hom f) :
    Set.range a ⊆ Set.range (hilbertAmbientMap f i T) ↔
      Set.range (a ≫ pullback.snd T.hom f) ⊆ Set.range i := by
  rw [Scheme.Pullback.range_fst_of_isPullback (isPullback_hilbertAmbientMap f i T)]
  exact ⟨fun h _ ⟨x, hx⟩ ↦ hx ▸ h (Set.mem_range_self x),
    fun h _ ⟨x, hx⟩ ↦ hx ▸ h (Set.mem_range_self x)⟩

private def restrictHilbertToOpen (T : Over S)
    (Z : (finiteFlatHilbertSupportedSubfunctor f i d).toFunctor.obj (op T)) :
    (finiteFlatHilbertSubfunctor (i ≫ f) d).toFunctor.obj (op T) := by
  let J := Z.val.val
  let j := hilbertAmbientMap f i T
  have hs : Set.range J.subschemeι ⊆ Set.range j :=
    (ambientOpenMap_range_iff f i T J.subschemeι).mpr Z.property
  let a := IsOpenImmersion.lift j J.subschemeι hs
  have ha : a ≫ j = J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have H : IsPullback a (𝟙 _) j J.subschemeι :=
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (snd := a)
      (f := J.subschemeι) (g := j) ⟨by simpa using ha.symm⟩).flip
  have : IsClosedImmersion a := MorphismProperty.of_isPullback H.flip
    (inferInstance : IsClosedImmersion J.subschemeι)
  have heq := Scheme.IdealSheafData.ker_eq_comap_of_isPullback J.subschemeι H
  rw [J.ker_subschemeι] at heq
  let e : J.subscheme ⟶ (J.comap j).subscheme :=
    IsClosedImmersion.lift (J.comap j).subschemeι a ((J.comap j).ker_subschemeι.trans_le heq.ge)
  have he : e ≫ (J.comap j).subschemeι = a := IsClosedImmersion.lift_fac _ _ _
  have : IsIso e := IsClosedImmersion.isIso_of_ker_eq a (J.comap j).subschemeι e he
    (heq.trans (J.comap j).ker_subschemeι.symm)
  refine ⟨J.comap j, hilbertCondition_of_comp_iso d e ?_ Z.val.property⟩
  rw [← Category.assoc, he, ← hilbertAmbientMap_fst f i T, ← Category.assoc, ha]

variable [IsSeparated f]

private theorem isClosedImmersion_hilbertFamilyInAmbient (T : Over S)
    (Z : (finiteFlatHilbertSubfunctor (i ≫ f) d).toFunctor.obj (op T)) :
    IsClosedImmersion (Z.val.subschemeι ≫ hilbertAmbientMap f i T) := by
  let p := Z.val.subschemeι ≫ hilbertAmbientMap f i T
  let q := pullback.fst T.hom f
  have : IsSeparated q := inferInstanceAs (IsSeparated (pullback.fst T.hom f))
  have hfin : IsFinite (p ≫ q) := by
    change IsFinite (Z.val.subschemeι ≫ hilbertAmbientMap f i T ≫ q)
    rw [hilbertAmbientMap_fst]
    exact Z.property.1
  have : IsProper p := IsProper.of_comp p q
  exact IsClosedImmersion.of_isPreimmersion p p.isClosedMap.isClosed_range

private def extendHilbertFromOpen (T : Over S)
    (Z : (finiteFlatHilbertSubfunctor (i ≫ f) d).toFunctor.obj (op T)) :
    (finiteFlatHilbertSupportedSubfunctor f i d).toFunctor.obj (op T) := by
  let I : (pullback T.hom (i ≫ f)).IdealSheafData := Z.val
  let j := hilbertAmbientMap f i T
  let J := I.map j
  have hcl : IsClosedImmersion (I.subschemeι ≫ j) :=
    isClosedImmersion_hilbertFamilyInAmbient f i d T Z
  let e : I.subscheme ⟶ J.subscheme := (I.subschemeι ≫ j).toImage
  have : IsIso e := inferInstanceAs (IsIso (I.subschemeι ≫ j).toImage)
  have hι : e ≫ J.subschemeι = I.subschemeι ≫ j := (I.subschemeι ≫ j).toImage_imageι
  have he : e ≫ J.subschemeι ≫ pullback.fst T.hom f =
      I.subschemeι ≫ pullback.fst T.hom (i ≫ f) := by
    rw [← Category.assoc, hι, Category.assoc, hilbertAmbientMap_fst]
  refine ⟨⟨J, hilbertCondition_of_comp_iso d e he Z.property⟩, ?_⟩
  change Set.range (J.subschemeι ≫ pullback.snd T.hom f) ⊆ Set.range i
  have hfac : (asIso e).inv ≫ I.subschemeι ≫ j ≫ pullback.snd T.hom f =
      J.subschemeι ≫ pullback.snd T.hom f := by
    rw [← Category.assoc I.subschemeι, ← hι, Category.assoc]
    exact (asIso e).inv_hom_id_assoc _
  rw [← hfac, hilbertAmbientMap_snd]
  rintro _ ⟨x, rfl⟩
  exact Set.mem_range_self _

private theorem extendHilbert_restrictHilbert (T : Over S)
    (Z : (finiteFlatHilbertSupportedSubfunctor f i d).toFunctor.obj (op T)) :
    extendHilbertFromOpen f i d T (restrictHilbertToOpen f i d T Z) = Z := by
    apply Subtype.ext
    apply Subtype.ext
    let J := Z.val.val
    let j := hilbertAmbientMap f i T
    change (J.comap j).map j = J
    have hs : Set.range J.subschemeι ⊆ Set.range j :=
      (ambientOpenMap_range_iff f i T J.subschemeι).mpr Z.property
    let a := IsOpenImmersion.lift j J.subschemeι hs
    have ha : a ≫ j = J.subschemeι := IsOpenImmersion.lift_fac _ _ _
    have H : IsPullback a (𝟙 _) j J.subschemeι :=
      (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (snd := a)
        (f := J.subschemeι) (g := j) ⟨by simpa using ha.symm⟩).flip
    have heq := Scheme.IdealSheafData.ker_eq_comap_of_isPullback J.subschemeι H
    rw [J.ker_subschemeι] at heq
    rw [← heq, Scheme.IdealSheafData.map_ker, ha, J.ker_subschemeι]
private theorem restrictHilbert_extendHilbert (T : Over S)
    (Z : (finiteFlatHilbertSubfunctor (i ≫ f) d).toFunctor.obj (op T)) :
    restrictHilbertToOpen f i d T (extendHilbertFromOpen f i d T Z) = Z := by
    apply Subtype.ext
    let I : (pullback T.hom (i ≫ f)).IdealSheafData := Z.val
    let j := hilbertAmbientMap f i T
    change (I.map j).comap j = I
    have : IsClosedImmersion (I.subschemeι ≫ j) :=
      isClosedImmersion_hilbertFamilyInAmbient f i d T Z
    have H : IsPullback I.subschemeι (𝟙 _) j (I.subschemeι ≫ j) :=
      (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (snd := I.subschemeι)
        (f := I.subschemeι ≫ j) (g := j) ⟨by simp⟩).flip
    change (I.subschemeι ≫ j).ker.comap j = I
    exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (I.subschemeι ≫ j) H).symm.trans
      I.ker_subschemeι

/-- On arbitrary tests, Hilbert families in the open correspond to ambient Hilbert families
supported in that open. -/
def finiteFlatHilbertOpenAmbientEquiv (T : Over S) :
    (finiteFlatHilbertSupportedSubfunctor f i d).toFunctor.obj (op T) ≃
      (finiteFlatHilbertSubfunctor (i ≫ f) d).toFunctor.obj (op T) where
  toFun := restrictHilbertToOpen f i d T
  invFun := extendHilbertFromOpen f i d T
  left_inv := extendHilbert_restrictHilbert f i d T
  right_inv := restrictHilbert_extendHilbert f i d T

/-- The open-ambient identification commutes with arbitrary change of test scheme. -/
def finiteFlatHilbertOpenAmbientIso :
    (finiteFlatHilbertSupportedSubfunctor f i d).toFunctor ≅
      (finiteFlatHilbertSubfunctor (i ≫ f) d).toFunctor :=
  NatIso.ofComponents (fun T ↦ (finiteFlatHilbertOpenAmbientEquiv f i d T.unop).toIso) (by
    intro T T' g
    apply ConcreteCategory.hom_ext
    intro Z
    apply Subtype.ext
    change (Z.val.val.comap ((Over.pullback f).map g.unop).left).comap
        (hilbertAmbientMap f i T'.unop) =
      (Z.val.val.comap (hilbertAmbientMap f i T.unop)).comap
        ((Over.pullback (i ≫ f)).map g.unop).left
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      hilbertAmbientMap_naturality])

#print axioms finiteFlatHilbertOpenAmbientEquiv
#print axioms finiteFlatHilbertOpenAmbientIso

end

end GonalityDensity
