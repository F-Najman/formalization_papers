import DensityAbelFamily
import DensityTernaryAbel

/-!
# Base change of the degree-divisor functor and its Abel morphism
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
  [IsProper f] [RelativeDimensionLE 1 f] {d : ℕ}

private abbrev Divisors (d : ℕ) {S X : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [RelativeDimensionLE 1 f] :=
  (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor

private theorem relativeDegree_comap_of_isPullback
    {Y Y' T T' : Scheme.{u}} {q : Y' ⟶ Y} {p : Y ⟶ T} {p' : Y' ⟶ T'}
    {a : T' ⟶ T} [IsProper p] [RelativeDimensionLE 1 p]
    (h : IsPullback q p' p a) (I : Y.IdealSheafData) (hI : I.IsRelativeEffectiveCartier p)
    (hd : (I.subschemeι ≫ p).finrank = fun _ ↦ d) :
    (I.comap q).IsRelativeEffectiveCartier p' ∧
      ((I.comap q).subschemeι ≫ p').finrank = fun _ ↦ d := by
  have : Flat (I.subschemeι ≫ p) := hI.flat
  have : IsFinite (I.subschemeι ≫ p) := hI.isFinite
  refine ⟨hI.comap_of_isPullback h, funext fun x ↦ ?_⟩
  exact (I.finrank_comap_of_isPullback _ _ _ _ h x).trans (congrFun hd (a x))

private def divisorBaseChangeForward (T : Over S')
    (D : (Divisors d (pullback.fst g f)).obj (op T)) :
    (Divisors d f).obj (op ((Over.map g).obj T)) := by
  let E := pullbackRightPullbackFstIso g f T.hom
  have h : IsPullback E.inv (pullback.fst (T.hom ≫ g) f)
      (pullback.fst T.hom (pullback.fst g f)) (𝟙 T.left) :=
    IsPullback.of_horiz_isIso ⟨by simp [E]⟩
  have hD := relativeDegree_comap_of_isPullback h D.val.val D.val.property D.property
  exact ⟨⟨D.val.val.comap E.inv, hD.1⟩, hD.2⟩

private def divisorBaseChangeInverse (T : Over S')
    (D : (Divisors d f).obj (op ((Over.map g).obj T))) :
    (Divisors d (pullback.fst g f)).obj (op T) := by
  let E := pullbackRightPullbackFstIso g f T.hom
  have h : IsPullback E.hom (pullback.fst T.hom (pullback.fst g f))
      (pullback.fst (T.hom ≫ g) f) (𝟙 T.left) :=
    IsPullback.of_horiz_isIso ⟨by simp [E]⟩
  have hD := relativeDegree_comap_of_isPullback h D.val.val D.val.property D.property
  exact ⟨⟨D.val.val.comap E.hom, hD.1⟩, hD.2⟩

private def divisorBaseChangeEquiv (T : Over S') :
    (Divisors d (pullback.fst g f)).obj (op T) ≃
      (Divisors d f).obj (op ((Over.map g).obj T)) where
  toFun := divisorBaseChangeForward f g T
  invFun := divisorBaseChangeInverse f g T
  left_inv D := Subtype.ext (Subtype.ext (by
    change (D.val.val.comap (pullbackRightPullbackFstIso g f T.hom).inv).comap
      (pullbackRightPullbackFstIso g f T.hom).hom = D.val.val
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]))
  right_inv D := Subtype.ext (Subtype.ext (by
    change (D.val.val.comap (pullbackRightPullbackFstIso g f T.hom).hom).comap
      (pullbackRightPullbackFstIso g f T.hom).inv = D.val.val
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]))

/-- The degree-divisor functor of a base-changed curve is the restriction of the original
degree-divisor functor to schemes over the new base. -/
def relativeDivisorBaseChangeIso (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor (pullback.fst g f) d).toFunctor ≅
      (Over.map g).op ⋙ (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor :=
  NatIso.ofComponents (fun T ↦ (divisorBaseChangeEquiv f g T.unop).toIso) (by
    intro T T' φ
    apply ConcreteCategory.hom_ext
    intro D
    apply Subtype.ext
    apply Subtype.ext
    change (D.val.val.comap ((Over.pullback (pullback.fst g f)).map φ.unop).left).comap
        (pullbackRightPullbackFstIso g f T'.unop.hom).inv =
      (D.val.val.comap (pullbackRightPullbackFstIso g f T.unop.hom).inv).comap
        ((Over.pullback f).map ((Over.map g).map φ.unop)).left
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Over.pullbackRightPullbackFstIso_inv_comp_pullback_map])

/-- A representing scheme for degree-`d` divisors base changes to a representing scheme
for degree-`d` divisors on the base-changed curve. -/
def relativeDivisorBaseChangeRepresentableBy {H : Over S}
    (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    (relativeEffectiveCartierDegreeSubfunctor (pullback.fst g f) d).toFunctor.RepresentableBy
      ((Over.pullback g).obj H) :=
  ((Over.mapPullbackAdj g).representableByComp e).ofIso (relativeDivisorBaseChangeIso f g d).symm

private theorem divisorPicardClass_baseChange (T : Over S')
    (D : (Divisors d (pullback.fst g f)).obj (op T)) :
    (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op T)
      (effectiveDivisorPicardClass (pullback.fst g f) D) =
        effectiveDivisorPicardClass f (divisorBaseChangeForward f g T D) := by
  let E := pullbackRightPullbackFstIso g f T.hom
  have hD := ((mem_relativeEffectiveCartierSubfunctor_obj_iff (pullback.fst g f)).mp
    D.val.property).isEffectiveCartier
  have hD' := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
    (divisorBaseChangeForward f g T D).val.property).isEffectiveCartier
  simp only [effectiveDivisorPicardClass, relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk,
    LineBundleClass.pullback_inv]
  rw [hD.pullback_mk_toInvertibleSheaf (g := E.inv) hD']
  rfl

variable [HasPicardScheme f] {H : Over S}
  (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

omit [HasPicardScheme f] in
private theorem divisorBaseChangeForward_homEquiv {T : Over S'}
    (ψ : T ⟶ (Over.pullback g).obj H) :
    divisorBaseChangeForward f g T ((relativeDivisorBaseChangeRepresentableBy f g e).homEquiv ψ) =
      e.homEquiv (((Over.mapPullbackAdj g).homEquiv T H).symm ψ) := by
  change divisorBaseChangeEquiv f g T ((divisorBaseChangeEquiv f g T).symm
    (e.homEquiv (((Over.mapPullbackAdj g).homEquiv T H).symm ψ))) = _
  exact Equiv.apply_symm_apply _ _

omit [IsProper f] [RelativeDimensionLE 1 f] in
private theorem picardSchemeBaseChangeRepresentableBy_apply {T : Over S'}
    (ψ : T ⟶ (Over.pullback g).obj (picardScheme f)) :
    (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op T)
      ((picardSchemeBaseChangeRepresentableBy f g).homEquiv ψ) =
        (picardSchemeRepresentableBy f).homEquiv
          (((Over.mapPullbackAdj g).homEquiv T (picardScheme f)).symm ψ) := by
  let E := (relativePicardFppfSheafBaseChangeIso f g)
  let q := ((Over.mapPullbackAdj g).homEquiv T (picardScheme f)).symm ψ
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun a ↦ a.hom) E.inv_hom_id) (op T))
    ((picardSchemeRepresentableBy f).homEquiv q)
  exact h

/-- The Abel map for the base-changed degree-divisor functor agrees with the base change of
the original Abel map under the canonical identification of Picard schemes. -/
theorem effectiveDivisorAbelMorphism_baseChange :
    effectiveDivisorAbelMorphism (pullback.fst g f) (relativeDivisorBaseChangeRepresentableBy f g e) ≫
      (picardSchemeBaseChangeIso f g).hom = (Over.pullback g).map (effectiveDivisorAbelMorphism f e) := by
  let H' := (Over.pullback g).obj H
  let ψ : H' ⟶ H' := 𝟙 _
  let β := effectiveDivisorAbelMorphism f e
  let μ := (picardSchemeBaseChangeIso f g)
  let κ := relativePicardFppfSheafBaseChangeIso f g
  let e' := relativeDivisorBaseChangeRepresentableBy f g e
  have h : ψ ≫ effectiveDivisorAbelMorphism (pullback.fst g f) e' =
      (ψ ≫ (Over.pullback g).map β) ≫ μ.inv := by
    apply (picardSchemeRepresentableBy (pullback.fst g f)).homEquiv.injective
    apply (ConcreteCategory.bijective_of_isIso (κ.hom.hom.app (op H'))).1
    rw [homEquiv_comp_effectiveDivisorAbelMorphism,
      picardSchemeRepresentableBy_homEquiv_comp_baseChangeIso_inv,
      divisorPicardClass_baseChange, picardSchemeBaseChangeRepresentableBy_apply,
      divisorBaseChangeForward_homEquiv, Adjunction.homEquiv_naturality_right_symm]
    exact (homEquiv_comp_effectiveDivisorAbelMorphism f e _).symm
  simpa only [ψ, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    congrArg (· ≫ μ.hom) h

/-- The special-fibre Picard morphism obtained by base change. -/
abbrev baseChangedPicardMorphism {T : Over S} (a : T ⟶ picardScheme f) :
    (Over.pullback g).obj T ⟶ picardScheme (pullback.fst g f) :=
  (Over.pullback g).map a ≫ (picardSchemeBaseChangeIso f g).inv

/-- A containment in the Abel image after restricting the base implies the corresponding
containment over the original base. For the generic point this supplies the dense-image input
to specialization. -/
theorem range_comp_baseChange_projection_subset_abel_image
    {T : Over S} (a : T ⟶ picardScheme f)
    (h : Set.range (baseChangedPicardMorphism f g a).left ⊆
      Set.range (effectiveDivisorAbelMorphism (pullback.fst g f)
        (relativeDivisorBaseChangeRepresentableBy f g e)).left) :
    Set.range (pullback.fst T.hom g ≫ a.left) ⊆ Set.range (effectiveDivisorAbelMorphism f e).left := by
  let μ := picardSchemeBaseChangeIso f g
  let β := effectiveDivisorAbelMorphism f e
  have ha : baseChangedPicardMorphism f g a ≫ μ.hom = (Over.pullback g).map a := by
    simp only [baseChangedPicardMorphism, Category.assoc, μ, Iso.inv_hom_id, Category.comp_id]
  have h' : Set.range ((Over.pullback g).map a).left ⊆ Set.range ((Over.pullback g).map β).left := by
    change Set.range ((Over.pullback g).map a).left ⊆
      Set.range ((Over.pullback g).map (effectiveDivisorAbelMorphism f e)).left
    rw [← ha, ← effectiveDivisorAbelMorphism_baseChange]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := h (Set.mem_range_self x)
    exact ⟨y, congrArg (fun z ↦ μ.hom.left z) hy⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h' (Set.mem_range_self x)
  let q := pullback.fst (picardScheme f).hom g
  have hwa := congrArg (fun k : pullback T.hom g ⟶ (picardScheme f).left ↦ k x)
    (Over.isPullback_pullback_map_left g a).w
  have hwb := congrArg (fun k : pullback H.hom g ⟶ (picardScheme f).left ↦ k y)
    (Over.isPullback_pullback_map_left g β).w
  exact ⟨pullback.fst H.hom g y, hwb.symm.trans ((congrArg (fun z ↦ q z) hy).trans hwa)⟩

/-- Containment in the proper Abel image can be specialized from a dense generic image.
This statement concerns ranges of scheme morphisms and holds for nonreduced parameters. -/
theorem range_baseChangedPicardMorphism_subset_abel_image
    [IsProper H.hom] [IsSeparated (picardScheme f).hom]
    {T : Over S} (a : T ⟶ picardScheme f)
    {G : Scheme.{u}} (j : G ⟶ T.left) (hj : DenseRange j)
    (hgen : Set.range (j ≫ a.left) ⊆ Set.range (effectiveDivisorAbelMorphism f e).left) :
    Set.range (baseChangedPicardMorphism f g a).left ⊆
      Set.range (effectiveDivisorAbelMorphism (pullback.fst g f)
        (relativeDivisorBaseChangeRepresentableBy f g e)).left := by
  let β := effectiveDivisorAbelMorphism f e
  let μ := picardSchemeBaseChangeIso f g
  let e₀ := relativeDivisorBaseChangeRepresentableBy f g e
  let β₀ := effectiveDivisorAbelMorphism (pullback.fst g f) e₀
  have : IsProper (β.left ≫ (picardScheme f).hom) := Over.w β ▸ inferInstanceAs (IsProper H.hom)
  have : IsProper β.left := IsProper.of_comp _ (picardScheme f).hom
  have h := range_subset_proper_image_after_baseChange g j a β hj hgen
  have hb : ((Over.pullback g).map β) ≫ μ.inv = β₀ := by
    rw [← effectiveDivisorAbelMorphism_baseChange f g e]
    simp only [β₀, e₀, μ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change Set.range (baseChangedPicardMorphism f g a).left ⊆ Set.range β₀.left
  rw [← hb]
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h (Set.mem_range_self x)
  exact ⟨y, congrArg (fun z ↦ μ.inv.left z) hy⟩

/-- A relative Picard morphism whose generic image lies in the relative Abel image gives
the divisor family on a reduced special fibre once the special Abel map is a closed immersion. -/
theorem exists_finite_flat_divisor_of_dense_abel_image
    [IsProper H.hom] [IsSeparated (picardScheme f).hom]
    [IsClosedImmersion (effectiveDivisorAbelMorphism (pullback.fst g f)
      (relativeDivisorBaseChangeRepresentableBy f g e)).left]
    {T : Over S} [IsReduced ((Over.pullback g).obj T).left] (a : T ⟶ picardScheme f)
    {G : Scheme.{u}} (j : G ⟶ T.left) (hj : DenseRange j)
    (hgen : Set.range (j ≫ a.left) ⊆ Set.range (effectiveDivisorAbelMorphism f e).left) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor (pullback.fst g f) d).toFunctor.obj
        (op ((Over.pullback g).obj T)),
      let p := D.val.val.subschemeι ≫ pullback.fst ((Over.pullback g).obj T).hom (pullback.fst g f)
      IsFinite p ∧ Flat p ∧ (∀ x, p.finrank x = d) ∧
        effectiveDivisorPicardClass (pullback.fst g f) D =
          (picardSchemeRepresentableBy (pullback.fst g f)).homEquiv (baseChangedPicardMorphism f g a) :=
  exists_finite_flat_divisor_of_abel_image (pullback.fst g f)
    (relativeDivisorBaseChangeRepresentableBy f g e) _
    (range_baseChangedPicardMorphism_subset_abel_image f g e a j hj hgen)

/-- A reduced parameter scheme mapping into the special fibre carries the Abel divisor
family even when the ambient special fibre is nonreduced. -/
theorem exists_finite_flat_divisor_on_reduced_source_of_dense_abel_image
    [IsProper H.hom] [IsSeparated (picardScheme f).hom]
    [IsClosedImmersion (effectiveDivisorAbelMorphism (pullback.fst g f)
      (relativeDivisorBaseChangeRepresentableBy f g e)).left]
    {T : Over S} (a : T ⟶ picardScheme f) {B : Over S'} [IsReduced B.left]
    (b : B ⟶ (Over.pullback g).obj T)
    {G : Scheme.{u}} (j : G ⟶ T.left) (hj : DenseRange j)
    (hgen : Set.range (j ≫ a.left) ⊆ Set.range (effectiveDivisorAbelMorphism f e).left) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor (pullback.fst g f) d).toFunctor.obj (op B),
      let p := D.val.val.subschemeι ≫ pullback.fst B.hom (pullback.fst g f)
      IsFinite p ∧ Flat p ∧ (∀ x, p.finrank x = d) ∧
        effectiveDivisorPicardClass (pullback.fst g f) D =
          (picardSchemeRepresentableBy (pullback.fst g f)).homEquiv
            (b ≫ baseChangedPicardMorphism f g a) := by
  apply exists_finite_flat_divisor_of_abel_image (pullback.fst g f)
    (relativeDivisorBaseChangeRepresentableBy f g e)
  have hr := range_baseChangedPicardMorphism_subset_abel_image f g e a j hj hgen
  rintro _ ⟨x, rfl⟩
  exact hr ⟨b.left x, rfl⟩

/-- Every fibre of a divisor family with prescribed Abel class is the unique divisor of
that class, when the Abel morphism is a closed immersion. This applies also after base change
to a nonreduced test scheme. -/
theorem eq_pullback_divisor_iff_abelClass_eq
    [IsClosedImmersion (effectiveDivisorAbelMorphism f e).left] {T U : Over S}
    (a : T ⟶ picardScheme f) (u : U ⟶ T)
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T))
    (hD : effectiveDivisorPicardClass f D = (picardSchemeRepresentableBy f).homEquiv a)
    (E : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op U)) :
    E = (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map u.op D ↔
      effectiveDivisorPicardClass f E = (picardSchemeRepresentableBy f).homEquiv (u ≫ a) := by
  let β := effectiveDivisorAbelMorphism f e
  let v := e.homEquiv.symm D
  have hv : v ≫ β = a := by
    apply (picardSchemeRepresentableBy f).homEquiv.injective
    rw [homEquiv_comp_effectiveDivisorAbelMorphism, Equiv.apply_symm_apply, hD]
  have hmap : e.homEquiv (u ≫ v) =
      (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map u.op D := by
    rw [e.homEquiv_comp, Equiv.apply_symm_apply]
  rw [← hmap, ← hv, ← Category.assoc, homEquiv_comp_effectiveDivisorAbelMorphism]
  constructor
  · exact congrArg (effectiveDivisorPicardClass f)
  · intro hE
    apply e.homEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Over.OverMorphism.ext
    apply (cancel_mono β.left).mp
    change ((e.homEquiv.symm E) ≫ β).left = ((u ≫ v) ≫ β).left
    apply congrArg Over.Hom.left
    apply (picardSchemeRepresentableBy f).homEquiv.injective
    rw [homEquiv_comp_effectiveDivisorAbelMorphism, homEquiv_comp_effectiveDivisorAbelMorphism,
      Equiv.apply_symm_apply, hE]

#print axioms relativeDivisorBaseChangeIso
#print axioms relativeDivisorBaseChangeRepresentableBy
#print axioms effectiveDivisorAbelMorphism_baseChange
#print axioms range_comp_baseChange_projection_subset_abel_image
#print axioms range_baseChangedPicardMorphism_subset_abel_image
#print axioms exists_finite_flat_divisor_of_dense_abel_image
#print axioms exists_finite_flat_divisor_on_reduced_source_of_dense_abel_image
#print axioms eq_pullback_divisor_iff_abelClass_eq

section CharacteristicThree

open NajmanSupersingular.YOneModel

variable {F : Type} [Field F] [CharP F 3] {Xₛ Sₛ : Scheme} (c : Xₛ ⟶ Sₛ)
  (t : baseField F ⟶ Sₛ) [IsProper c] [RelativeDimensionLE 1 c] [HasPicardScheme c]
  [IsSeparated (picardScheme c).hom] [SmoothOfRelativeDimension 1 (pullback.fst t c)]
  [GeometricallyIntegral (pullback.fst t c)]
  (n : ℕ) {m : ℕ} {Hₛ : Over Sₛ} [IsProper Hₛ.hom]
  (r : (relativeEffectiveCartierDegreeSubfunctor c m).toFunctor.RepresentableBy Hₛ)
  (i : geometricCurve (towerLevel n) F ⟶ pullback t c) [IsOpenImmersion i]
  (hi : i ≫ pullback.fst t c = structureMap (towerLevel n) F)

include hi in
/-- The relative Abel morphism specializes to a closed immersion at the given
characteristic-three modular gonality threshold. -/
theorem isClosedImmersion_baseChangedModularAbelMorphism
    (hd : 96 * (m : ℚ) < (ArithmeticFunction.jordanTotient 2 (towerLevel n) : ℚ) / 2) :
    IsClosedImmersion (effectiveDivisorAbelMorphism (pullback.fst t c)
      (relativeDivisorBaseChangeRepresentableBy c t r)).left := by
  have : IsProper ((Over.pullback t).obj Hₛ).hom :=
    inferInstanceAs (IsProper (pullback.snd Hₛ.hom t))
  have : IsSeparated (picardScheme (pullback.fst t c)).hom := by
    let μ := picardSchemeBaseChangeIso c t
    rw [← Over.w μ.hom]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsSeparated) μ.hom.left _).mpr
      (inferInstanceAs (IsSeparated (pullback.snd (picardScheme c).hom t)))
  exact isClosedImmersion_effectiveDivisorAbelMorphism_char_three n (pullback.fst t c) i hi
    (relativeDivisorBaseChangeRepresentableBy c t r) hd

include hi in
/-- The family part of Lemma 4.2 for the characteristic-three modular model. The Abel map
on the special fibre is a closed immersion under the numerical bound of Theorem 1.3(a). -/
theorem exists_finite_flat_divisor_specializing_modular_abel_image
    (hd : 96 * (m : ℚ) < (ArithmeticFunction.jordanTotient 2 (towerLevel n) : ℚ) / 2)
    {T : Over Sₛ} [IsReduced ((Over.pullback t).obj T).left] (a : T ⟶ picardScheme c)
    {G : Scheme} (j : G ⟶ T.left) (hj : DenseRange j)
    (hgen : Set.range (j ≫ a.left) ⊆ Set.range (effectiveDivisorAbelMorphism c r).left) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor (pullback.fst t c) m).toFunctor.obj
        (op ((Over.pullback t).obj T)),
      let p := D.val.val.subschemeι ≫ pullback.fst ((Over.pullback t).obj T).hom (pullback.fst t c)
      IsFinite p ∧ Flat p ∧ (∀ x, p.finrank x = m) ∧
        effectiveDivisorPicardClass (pullback.fst t c) D =
          (picardSchemeRepresentableBy (pullback.fst t c)).homEquiv (baseChangedPicardMorphism c t a) := by
  have := isClosedImmersion_baseChangedModularAbelMorphism c t n r i hi hd
  exact exists_finite_flat_divisor_of_dense_abel_image c t r a j hj hgen

include hi in
/-- The characteristic-three modular Abel divisor family on any reduced scheme mapping
to the special parameter scheme, including the reduced identity subgroup. -/
theorem exists_finite_flat_divisor_specializing_modular_abel_image_on_reduced_source
    (hd : 96 * (m : ℚ) < (ArithmeticFunction.jordanTotient 2 (towerLevel n) : ℚ) / 2)
    {T : Over Sₛ} (a : T ⟶ picardScheme c) {B : Over (baseField F)} [IsReduced B.left]
    (b : B ⟶ (Over.pullback t).obj T)
    {G : Scheme} (j : G ⟶ T.left) (hj : DenseRange j)
    (hgen : Set.range (j ≫ a.left) ⊆ Set.range (effectiveDivisorAbelMorphism c r).left) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor (pullback.fst t c) m).toFunctor.obj (op B),
      let p := D.val.val.subschemeι ≫ pullback.fst B.hom (pullback.fst t c)
      IsFinite p ∧ Flat p ∧ (∀ x, p.finrank x = m) ∧
        effectiveDivisorPicardClass (pullback.fst t c) D =
          (picardSchemeRepresentableBy (pullback.fst t c)).homEquiv
            (b ≫ baseChangedPicardMorphism c t a) := by
  have := isClosedImmersion_baseChangedModularAbelMorphism c t n r i hi hd
  exact exists_finite_flat_divisor_on_reduced_source_of_dense_abel_image c t r a b j hj hgen

#print axioms isClosedImmersion_baseChangedModularAbelMorphism
#print axioms exists_finite_flat_divisor_specializing_modular_abel_image
#print axioms exists_finite_flat_divisor_specializing_modular_abel_image_on_reduced_source

end CharacteristicThree

end

end GonalityDensity
