import DensityHilbertChartOpen
import TauCeti.AlgebraicGeometry.IdealSheaf.IncidenceLocus

/-!
# The Hilbert functor of a closed ambient subscheme

Ideal containment identifies the finite flat Hilbert functor of a closed subscheme with the
corresponding subfunctor of the ambient Hilbert functor. The incidence locus represents this
condition on a Hilbert scheme.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {X Y S : Scheme.{u}} (f : Y ⟶ S) (i : X ⟶ Y)

/-- The map of ambient schemes on the test scheme `T`. -/
def hilbertAmbientMap (T : Over S) : pullback T.hom (i ≫ f) ⟶ pullback T.hom f :=
  pullback.lift (pullback.fst T.hom (i ≫ f)) (pullback.snd T.hom (i ≫ f) ≫ i)
    (by rw [Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
theorem hilbertAmbientMap_fst (T : Over S) :
    hilbertAmbientMap f i T ≫ pullback.fst T.hom f = pullback.fst T.hom (i ≫ f) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem hilbertAmbientMap_snd (T : Over S) :
    hilbertAmbientMap f i T ≫ pullback.snd T.hom f = pullback.snd T.hom (i ≫ f) ≫ i :=
  pullback.lift_snd _ _ _

theorem isPullback_hilbertAmbientMap (T : Over S) :
    IsPullback (hilbertAmbientMap f i T) (pullback.snd T.hom (i ≫ f)) (pullback.snd T.hom f) i := by
  apply IsPullback.of_right (h₁₂ := pullback.fst T.hom f) (v₁₃ := T.hom) (h₂₂ := f) _
    (hilbertAmbientMap_snd f i T) (IsPullback.of_hasPullback T.hom f)
  rw [hilbertAmbientMap_fst]
  exact IsPullback.of_hasPullback T.hom (i ≫ f)

instance [IsClosedImmersion i] (T : Over S) : IsClosedImmersion (hilbertAmbientMap f i T) :=
  MorphismProperty.of_isPullback (isPullback_hilbertAmbientMap f i T).flip inferInstance

theorem hilbertAmbientMap_naturality {T T' : Over S} (g : T' ⟶ T) :
    hilbertAmbientMap f i T' ≫ ((Over.pullback f).map g).left =
      ((Over.pullback (i ≫ f)).map g).left ≫ hilbertAmbientMap f i T := by
  apply pullback.hom_ext <;> simp

variable [IsClosedImmersion i] (d : ℕ)

theorem hilbertAmbientMap_ker (T : Over S) :
    (hilbertAmbientMap f i T).ker = i.ker.comap (pullback.snd T.hom f) :=
  Scheme.IdealSheafData.ker_eq_comap_of_isPullback i (isPullback_hilbertAmbientMap f i T)

/-- Families in the ambient Hilbert functor whose ideals contain the ideal of the closed
ambient subscheme. -/
def finiteFlatHilbertContainedSubfunctor : Subfunctor (finiteFlatHilbertSubfunctor f d).toFunctor where
  obj T := {Z | i.ker.comap (pullback.snd T.unop.hom f) ≤ Z.val}
  map g _ h := by
    change i.ker.comap (pullback.snd _ f) ≤
      Scheme.IdealSheafData.comap _ ((Over.pullback f).map g.unop).left
    simpa only [← Scheme.IdealSheafData.comap_comp, Over.pullback_map_left, pullback.lift_snd] using
      Scheme.IdealSheafData.comap_mono ((Over.pullback f).map g.unop).left h

private abbrev HilbertCondition {P T : Scheme.{u}} (p : P ⟶ T) (d : ℕ) :=
  IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ p.finrank = fun _ ↦ d

private theorem hilbertCondition_comp_iso_iff {P Q T : Scheme.{u}} (p : Q ⟶ T)
    (e : P ⟶ Q) [IsIso e] : HilbertCondition (e ≫ p) d ↔ HilbertCondition p d := by
  simp only [HilbertCondition, MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite),
    MorphismProperty.cancel_left_of_respectsIso (P := @Flat),
    MorphismProperty.cancel_left_of_respectsIso (P := @LocallyOfFinitePresentation)]
  constructor <;> rintro ⟨hfin, hflat, hfp, hr⟩
  · have : Flat p := hflat
    exact ⟨hfin, hflat, hfp, (Scheme.Hom.finrank_comp_left_of_isIso e p).symm.trans hr⟩
  · have : Flat p := hflat
    exact ⟨hfin, hflat, hfp, (Scheme.Hom.finrank_comp_left_of_isIso e p).trans hr⟩

private theorem hilbertCondition_map_iff (T : Over S)
    (I : (pullback T.hom (i ≫ f)).IdealSheafData) :
    HilbertCondition ((I.map (hilbertAmbientMap f i T)).subschemeι ≫ pullback.fst T.hom f) d ↔
      HilbertCondition (I.subschemeι ≫ pullback.fst T.hom (i ≫ f)) d := by
  let j := hilbertAmbientMap f i T
  let e : I.subscheme ⟶ (I.map j).subscheme := (I.subschemeι ≫ j).toImage
  have he : IsIso e := inferInstanceAs (IsIso (I.subschemeι ≫ j).toImage)
  have hι : e ≫ (I.map j).subschemeι = I.subschemeι ≫ j :=
    (I.subschemeι ≫ j).toImage_imageι
  have h : e ≫ (I.map j).subschemeι ≫ pullback.fst T.hom f =
      I.subschemeι ≫ pullback.fst T.hom (i ≫ f) := by
    rw [← Category.assoc, hι, Category.assoc]
    exact congrArg (fun a ↦ I.subschemeι ≫ a) (hilbertAmbientMap_fst f i T)
  rw [← h]
  exact (hilbertCondition_comp_iso_iff d _ e).symm

/-- On any test scheme, the two ways of describing a family in a closed ambient subscheme
are inverse. The inverse to viewing it in the ambient scheme is inverse image of ideal
sheaves along the base-changed closed immersion. -/
def finiteFlatHilbertClosedAmbientEquiv (T : Over S) :
    (finiteFlatHilbertContainedSubfunctor f i d).toFunctor.obj (op T) ≃
      (finiteFlatHilbertSubfunctor (i ≫ f) d).toFunctor.obj (op T) where
  toFun Z := by
    let j := hilbertAmbientMap f i T
    refine ⟨Z.val.val.comap j, (hilbertCondition_map_iff f i d T _).mp ?_⟩
    have h : j.ker ≤ Z.val.val := (hilbertAmbientMap_ker f i T).le.trans Z.property
    rw [Scheme.IdealSheafData.map_comap_of_isClosedImmersion, sup_eq_left.mpr h]
    exact Z.val.property
  invFun Z := by
    let j := hilbertAmbientMap f i T
    refine ⟨⟨Z.val.map j, (hilbertCondition_map_iff f i d T Z.val).mpr Z.property⟩, ?_⟩
    change i.ker.comap (pullback.snd T.hom f) ≤ Z.val.map j
    rw [← hilbertAmbientMap_ker f i T, Scheme.IdealSheafData.le_map_iff_comap_le, j.comap_ker_self]
    exact bot_le
  left_inv Z := by
    apply Subtype.ext
    apply Subtype.ext
    change (Z.val.val.comap (hilbertAmbientMap f i T)).map (hilbertAmbientMap f i T) = Z.val.val
    rw [Scheme.IdealSheafData.map_comap_of_isClosedImmersion,
      sup_eq_left.mpr ((hilbertAmbientMap_ker f i T).le.trans Z.property)]
  right_inv Z := by
    apply Subtype.ext
    change (Z.val.map (hilbertAmbientMap f i T)).comap (hilbertAmbientMap f i T) = Z.val
    exact Scheme.IdealSheafData.comap_map_of_isClosedImmersion Z.val (hilbertAmbientMap f i T)

/-- The closed-ambient identification commutes with arbitrary change of test scheme. -/
def finiteFlatHilbertClosedAmbientIso :
    (finiteFlatHilbertContainedSubfunctor f i d).toFunctor ≅
      (finiteFlatHilbertSubfunctor (i ≫ f) d).toFunctor :=
  NatIso.ofComponents (fun T ↦ (finiteFlatHilbertClosedAmbientEquiv f i d T.unop).toIso) (by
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

#print axioms finiteFlatHilbertClosedAmbientEquiv
#print axioms finiteFlatHilbertClosedAmbientIso

section Incidence

variable {H : Over S}
  (r : (finiteFlatHilbertSubfunctor f d).toFunctor.RepresentableBy H)

/-- The ideal of the closed locus in the ambient Hilbert scheme where its universal
subscheme lies in the given closed ambient subscheme. -/
def finiteFlatHilbertIncidence : H.left.IdealSheafData := by
  let Z := r.homEquiv (𝟙 H)
  let p := Z.val.subschemeι ≫ pullback.fst H.hom f
  haveI : IsFinite p := Z.property.1
  haveI : Flat p := Z.property.2.1
  haveI : LocallyOfFinitePresentation p := Z.property.2.2.1
  exact Scheme.IdealSheafData.incidenceLocus (pullback.fst H.hom f)
    (i.ker.comap (pullback.snd H.hom f)) Z.val

omit [IsClosedImmersion i] in
theorem finiteFlatHilbertIncidence_le_ker_iff {T : Over S} (a : T ⟶ H) :
    finiteFlatHilbertIncidence f i d r ≤ a.left.ker ↔
      i.ker.comap (pullback.snd T.hom f) ≤ (r.homEquiv a).val := by
  let Z := r.homEquiv (𝟙 H)
  let p := Z.val.subschemeι ≫ pullback.fst H.hom f
  have : IsFinite p := Z.property.1
  have : Flat p := Z.property.2.1
  have : LocallyOfFinitePresentation p := Z.property.2.2.1
  let A := i.ker.comap (pullback.snd H.hom f)
  let q := ((Over.pullback f).map a).left
  change Scheme.IdealSheafData.incidenceLocus (pullback.fst H.hom f) A Z.val ≤ a.left.ker ↔ _
  rw [Scheme.IdealSheafData.incidenceLocus_le_ker_iff_of_isPullback A Z.val
    (Over.isPullback_pullback_map_left f a)]
  have hA : A.comap q = i.ker.comap (pullback.snd T.hom f) := by
    rw [show A = i.ker.comap (pullback.snd H.hom f) from rfl,
      ← Scheme.IdealSheafData.comap_comp]
    simp [q]
  rw [hA, r.homEquiv_eq]
  rfl

/-- The incidence scheme representing finite flat subschemes lying in the closed ambient. -/
def finiteFlatHilbertIncidenceScheme : Over S :=
  Over.mk ((finiteFlatHilbertIncidence f i d r).subschemeι ≫ H.hom)

/-- The incidence scheme is a closed subscheme of the ambient Hilbert scheme. -/
def finiteFlatHilbertIncidenceIncl : finiteFlatHilbertIncidenceScheme f i d r ⟶ H :=
  Over.homMk (finiteFlatHilbertIncidence f i d r).subschemeι rfl

private def incidenceHomToPoint {T : Over S} (a : T ⟶ finiteFlatHilbertIncidenceScheme f i d r) :
    (finiteFlatHilbertContainedSubfunctor f i d).toFunctor.obj (op T) := by
  let D := finiteFlatHilbertIncidence f i d r
  let j := finiteFlatHilbertIncidenceIncl f i d r
  refine ⟨r.homEquiv (a ≫ j), (finiteFlatHilbertIncidence_le_ker_iff f i d r (a ≫ j)).mp ?_⟩
  change D ≤ (a.left ≫ D.subschemeι).ker
  exact D.ker_subschemeι.symm.trans_le (Scheme.Hom.le_ker_comp a.left D.subschemeι)

private def incidenceHomOfPoint {T : Over S}
    (Z : (finiteFlatHilbertContainedSubfunctor f i d).toFunctor.obj (op T)) :
    T ⟶ finiteFlatHilbertIncidenceScheme f i d r := by
  let D := finiteFlatHilbertIncidence f i d r
  let j := finiteFlatHilbertIncidenceIncl f i d r
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion D.subschemeι)
  let b := r.homEquiv.symm Z.val
  have hb : D ≤ b.left.ker := (finiteFlatHilbertIncidence_le_ker_iff f i d r b).mpr
    (by rw [Equiv.apply_symm_apply]; exact Z.property)
  have hj : j.left.ker ≤ b.left.ker := D.ker_subschemeι.trans_le hb
  let a := IsClosedImmersion.lift j.left b.left hj
  exact Over.homMk a (by
    change a ≫ (j.left ≫ H.hom) = T.hom
    rw [← Category.assoc, IsClosedImmersion.lift_fac]
    exact Over.w b)

omit [IsClosedImmersion i] in
private theorem incidenceHomOfPoint_comp {T : Over S}
    (Z : (finiteFlatHilbertContainedSubfunctor f i d).toFunctor.obj (op T)) :
    incidenceHomOfPoint f i d r Z ≫ finiteFlatHilbertIncidenceIncl f i d r =
      r.homEquiv.symm Z.val := by
  let j := finiteFlatHilbertIncidenceIncl f i d r
  have : IsClosedImmersion j.left :=
    inferInstanceAs (IsClosedImmersion (finiteFlatHilbertIncidence f i d r).subschemeι)
  apply Over.OverMorphism.ext
  change (incidenceHomOfPoint f i d r Z).left ≫ j.left = (r.homEquiv.symm Z.val).left
  exact IsClosedImmersion.lift_fac j.left (r.homEquiv.symm Z.val).left _

private def incidenceHomEquiv (T : Over S) :
    (T ⟶ finiteFlatHilbertIncidenceScheme f i d r) ≃
      (finiteFlatHilbertContainedSubfunctor f i d).toFunctor.obj (op T) where
  toFun := incidenceHomToPoint f i d r
  invFun := incidenceHomOfPoint f i d r
  left_inv a := by
    let j := finiteFlatHilbertIncidenceIncl f i d r
    have : IsClosedImmersion j.left :=
      inferInstanceAs (IsClosedImmersion (finiteFlatHilbertIncidence f i d r).subschemeι)
    apply Over.OverMorphism.ext
    apply (cancel_mono j.left).mp
    change (incidenceHomOfPoint f i d r (incidenceHomToPoint f i d r a) ≫ j).left =
      (a ≫ j).left
    apply congrArg CommaMorphism.left
    calc
      _ = r.homEquiv.symm (r.homEquiv (a ≫ j)) :=
        incidenceHomOfPoint_comp f i d r (incidenceHomToPoint f i d r a)
      _ = _ := Equiv.symm_apply_apply _ _
  right_inv Z := by
    apply Subtype.ext
    change r.homEquiv (incidenceHomOfPoint f i d r Z ≫ finiteFlatHilbertIncidenceIncl f i d r) = Z.val
    exact (congrArg r.homEquiv (incidenceHomOfPoint_comp f i d r Z)).trans (Equiv.apply_symm_apply _ _)

/-- A Hilbert scheme for the larger ambient scheme gives a Hilbert scheme for any
closed subscheme, by taking the incidence locus of the universal finite family. -/
def finiteFlatHilbertClosedAmbientRepresentableBy :
    (finiteFlatHilbertSubfunctor (i ≫ f) d).toFunctor.RepresentableBy
      (finiteFlatHilbertIncidenceScheme f i d r) :=
  (show (finiteFlatHilbertContainedSubfunctor f i d).toFunctor.RepresentableBy
      (finiteFlatHilbertIncidenceScheme f i d r) from
    { homEquiv := fun {T} ↦ incidenceHomEquiv f i d r T
      homEquiv_comp := by
        intro T T' a b
        apply Subtype.ext
        let j := finiteFlatHilbertIncidenceIncl f i d r
        change r.homEquiv ((a ≫ b) ≫ j) =
          (finiteFlatHilbertSubfunctor f d).toFunctor.map a.op (r.homEquiv (b ≫ j))
        rw [Category.assoc, r.homEquiv_comp] }).ofIso (finiteFlatHilbertClosedAmbientIso f i d)

end Incidence

/-- Representability of the finite flat Hilbert functor is inherited by closed ambient
subschemes. -/
theorem isRepresentable_finiteFlatHilbert_of_closedImmersion
    (h : (finiteFlatHilbertSubfunctor f d).toFunctor.IsRepresentable) :
    (finiteFlatHilbertSubfunctor (i ≫ f) d).toFunctor.IsRepresentable := by
  obtain ⟨H, ⟨r⟩⟩ := h
  exact (finiteFlatHilbertClosedAmbientRepresentableBy f i d r).isRepresentable

open AffineHilbertComparison in
/-- Every affine scheme over an affine base has a finite flat Hilbert scheme.
The construction uses a polynomial ring surjecting onto its coordinate ring. -/
theorem isRepresentable_finiteFlatHilbert_of_isAffine {R : Type u} [CommRing R] {A : Scheme.{u}}
    [IsAffine A] (g : A ⟶ Spec (.of R)) (n : ℕ) :
    (finiteFlatHilbertSubfunctor g n).toFunctor.IsRepresentable := by
  let B := Γ(A, ⊤)
  let : Algebra R B := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom.toAlgebra
  let e : MvPolynomial B R →ₐ[R] B := MvPolynomial.aeval (fun a : B ↦ a)
  let j := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hj : IsClosedImmersion j :=
    IsClosedImmersion.spec_of_surjective _ (fun b ↦ ⟨MvPolynomial.X b, MvPolynomial.aeval_X _ _⟩)
  let k := A.isoSpec.hom ≫ j
  have : IsClosedImmersion k := inferInstanceAs (IsClosedImmersion (A.isoSpec.hom ≫ j))
  have hk : k ≫ affineSpaceMap B R = g := by
    have he : j ≫ affineSpaceMap B R = Spec.algebraMap R B := by
      rw [affineSpaceMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext e.commutes)
    rw [show k = A.isoSpec.hom ≫ j from rfl, Category.assoc, he, Spec.algebraMap]
    rw [show algebraMap R B = ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom from rfl,
      CommRingCat.ofHom_hom, Spec.map_comp, Scheme.isoSpec_hom,
      ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  rw [← hk]
  exact isRepresentable_finiteFlatHilbert_of_closedImmersion (affineSpaceMap B R) k n
    isRepresentable_hilbertAffineSpace

#print axioms finiteFlatHilbertIncidence_le_ker_iff
#print axioms finiteFlatHilbertClosedAmbientRepresentableBy
#print axioms isRepresentable_finiteFlatHilbert_of_closedImmersion
#print axioms isRepresentable_finiteFlatHilbert_of_isAffine

end

end GonalityDensity
