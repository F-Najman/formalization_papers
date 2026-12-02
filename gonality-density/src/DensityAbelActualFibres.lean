import DensityAbelAffineFibers
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

/-!
# Abel fibres below gonality

For the actual Tau Ceti morphism representing effective relative Cartier divisors,
the fibre over an algebraically closed point is an empty scheme or a reduced point
in degree below gonality. The proof uses uniqueness of divisor families on arbitrary
test schemes, after fppf localization of the representing Picard class.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u
variable {S X : Scheme.{u}} (f : X ⟶ S) {T : Over S}

private theorem fppf_cover_of_openCover {U : Over S} (R : Sieve U)
    (O : U.left.OpenCover)
    (h : ∀ i, R (Over.homMk (U := Over.mk (O.f i ≫ U.hom)) (V := U) (O.f i) rfl)) :
    R ∈ (Scheme.fppfTopology.over S) U := by
  rw [GrothendieckTopology.mem_over_iff]
  apply Scheme.zariskiTopology_le_fppfTopology
  refine Scheme.zariskiTopology.superset_covering ?_ O.mem_grothendieckTopology
  rintro Z _ ⟨V, b, _, ⟨i⟩, rfl⟩
  rw [Sieve.overEquiv_iff]
  exact R.downward_closed (h i) (Over.homMk (U := Over.mk ((b ≫ O.f i) ≫ U.hom))
    (V := Over.mk (O.f i ≫ U.hom)) b (Category.assoc _ _ _).symm)

/-- The sieve on which two line-bundle classes become equal after pullback. -/
def pullbackClassEqualitySieve (L M : LineBundleClass (pullback T.hom f)) : Sieve T :=
  { arrows := fun U a ↦ LineBundleClass.pullback ((Over.pullback f).map a).left L =
        LineBundleClass.pullback ((Over.pullback f).map a).left M
    downward_closed := fun {U V} a ha b ↦ by
      have he := congrArg Over.Hom.left ((Over.pullback f).map_comp b a)
      change LineBundleClass.pullback ((Over.pullback f).map (b ≫ a)).left L =
        LineBundleClass.pullback ((Over.pullback f).map (b ≫ a)).left M
      rw [he, Over.comp_left, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp, ha] }

private theorem mem_pullbackClassEqualitySieve_of_relative_eq
    (L M : LineBundleClass (pullback T.hom f)) {U : Over S} (a : U ⟶ T)
    (hquot : relativePicardAddPresheafMk f (op U)
        (LineBundleClass.pullback ((Over.pullback f).map a).left L) =
      relativePicardAddPresheafMk f (op U)
        (LineBundleClass.pullback ((Over.pullback f).map a).left M)) :
    (pullbackClassEqualitySieve f L M).pullback a ∈ (Scheme.fppfTopology.over S) U := by
  let R := pullbackClassEqualitySieve f L M
  let L' := LineBundleClass.pullback ((Over.pullback f).map a).left L
  let M' := LineBundleClass.pullback ((Over.pullback f).map a).left M
  have hzero : relativePicardAddPresheafMk f (op U) (L' / M') = 0 := by
    rw [relativePicardAddPresheafMk_div, hquot, sub_self]
  obtain ⟨N, hN⟩ := (relativePicardAddPresheafMk_eq_zero_iff f _ _).mp hzero
  change LineBundleClass.pullback (pullback.fst U.hom f) N = L' / M' at hN
  obtain ⟨B, rfl⟩ := LineBundleClass.mk_surjective N
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible U.left B.obj := B.property
  obtain ⟨ι, W, hW, htriv⟩ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp B.property
  have hpart (i : ι) : R.pullback a
      (Over.homMk (U := Over.mk ((W i).ι ≫ U.hom)) (V := U) (W i).ι rfl) := by
    let b : Over.mk ((W i).ι ≫ U.hom) ⟶ U := Over.homMk (W i).ι rfl
    let v := ((Over.pullback f).map b).left
    have hBN : LineBundleClass.pullback b.left (LineBundleClass.mk B) = 1 := by
      change LineBundleClass.pullback (W i).ι (LineBundleClass.mk B) = 1
      rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
      exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (W i).ι).app B.obj).symm ≪≫
        (htriv i).some.symm⟩
    have hgeom := (Over.isPullback_pullback_map_left f b).w
    change v ≫ pullback.fst U.hom f = _ at hgeom
    have hv : LineBundleClass.pullback v (L' / M') = 1 := by
      rw [← hN, LineBundleClass.pullback_comp, hgeom, ← LineBundleClass.pullback_comp,
        hBN, LineBundleClass.pullback_one]
    have hh : LineBundleClass.pullback v L' / LineBundleClass.pullback v M' = 1 :=
      (map_div (LineBundleClass.pullbackHom v) L' M').symm.trans hv
    change LineBundleClass.pullback ((Over.pullback f).map (b ≫ a)).left L =
      LineBundleClass.pullback ((Over.pullback f).map (b ≫ a)).left M
    have he := congrArg Over.Hom.left ((Over.pullback f).map_comp b a)
    rw [he, Over.comp_left, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp]
    exact div_eq_one.mp hh
  exact fppf_cover_of_openCover (R.pullback a) (U.left.openCoverOfIsOpenCover W hW) hpart

/-- Two classes with the same image in the relative fppf Picard sheaf agree as actual
line-bundle classes after passing to a covering sieve. -/
theorem exists_fppf_cover_pullback_class_eq
    (L M : LineBundleClass (pullback T.hom f))
    (h : (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) L) =
      (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) M)) :
    pullbackClassEqualitySieve f L M ∈ (Scheme.fppfTopology.over S) T := by
  let Q := Presheaf.equalizerSieve (relativePicardAddPresheafMk f (op T) L)
    (relativePicardAddPresheafMk f (op T) M)
  have hQ : Q ∈ (Scheme.fppfTopology.over S) T :=
    Presheaf.equalizerSieve_mem (Scheme.fppfTopology.over S) (relativePicardToFppfSheaf f) _ _ h
  refine (Scheme.fppfTopology.over S).transitive hQ _ ?_
  intro U a ha
  apply mem_pullbackClassEqualitySieve_of_relative_eq f L M a
  simpa only [Q, Presheaf.equalizerSieve_apply, relativePicardAddPresheaf_map_mk,
    Quiver.Hom.unop_op] using ha

#print axioms exists_fppf_cover_pullback_class_eq

end

end GonalityDensity

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {S C : Scheme.{u}} (f : C ⟶ S) [IsProper f] [RelativeDimensionLE 1 f]
  {d : ℕ}

private abbrev AbelDivisor (T : Over S) :=
  (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T)

private def abelIdealClass {T : Over S} (D : AbelDivisor f (d := d) T) :
    LineBundleClass (pullback T.hom f) :=
  LineBundleClass.mk (((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
    D.val.property).isEffectiveCartier).toInvertibleSheaf

private theorem abelIdealClass_map {T U : Over S} (a : U ⟶ T) (D : AbelDivisor f (d := d) T) :
    LineBundleClass.pullback ((Over.pullback f).map a).left (abelIdealClass f D) =
      abelIdealClass f ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map a.op D) := by
  let E := (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map a.op D
  have hD := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property).isEffectiveCartier
  have hE := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp E.val.property).isEffectiveCartier
  exact hD.pullback_mk_toInvertibleSheaf hE

section FieldCurve

variable [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
  {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)

local instance : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩

local instance : IsIntegral (pullback g f) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst g f)

/-- Uniqueness of a fixed Abel class after affine scalar extension. The equality is one of
relative effective Cartier divisors, with no reducedness condition on the affine base. -/
theorem abelDivisor_eq_of_affine_fixed_class
    {A : Type u} [CommRing A] (s : Spec (.of A) ⟶ Spec (.of K))
    (hd : d < gonality K (pullback g f).functionField)
    (D : AbelDivisor f (d := d) (Over.mk g))
    (E : AbelDivisor f (d := d) (Over.mk (s ≫ g)))
    (hclass : abelIdealClass f E = abelIdealClass f
      ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map
        (Over.homMk s rfl : Over.mk (s ≫ g) ⟶ Over.mk g).op D)) :
    E = (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map
      (Over.homMk s rfl : Over.mk (s ≫ g) ⟶ Over.mk g).op D := by
  obtain ⟨φ, rfl⟩ : ∃ φ : CommRingCat.of K ⟶ CommRingCat.of A, Spec.map φ = s :=
    ⟨_, Spec.map_preimage s⟩
  let _ : Algebra K A := φ.hom.toAlgebra
  let U := Over.mk (Spec.map φ ≫ g)
  let t : U ⟶ Over.mk g := Over.homMk (Spec.map φ) rfl
  let X := pullback g f
  let Y := pullback U.hom f
  let _ : Y.Over (Spec (.of A)) := ⟨pullback.fst U.hom f⟩
  let q := ((Over.pullback f).map t).left
  have hp : IsProper (X ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.fst g f))
  have hs : SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g f))
  have : X.IsCurveOver K := Scheme.IsCurveOver.of_smooth K X
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of K))
  have H : IsPullback q (Y ↘ Spec (.of A)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) := Over.isPullback_pullback_map_left f t
  have : Flat q := MorphismProperty.of_isPullback (P := @Flat) H.flip
    (inferInstance : Flat (Spec.map φ))
  have : GeometricallyIntegral (X ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst g f))
  have hK : IsIntegrallyClosedIn K X.functionField :=
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := K) (X := X)
  let I := D.val.val
  let J := E.val.val
  have hI := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property
  have hJ := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp E.val.property
  have hdegI := congrFun ((mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mp D.property)
    (IsLocalRing.closedPoint K)
  have hdegJ := congrFun ((mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mp E.property)
  have hclass' := (abelIdealClass_map f t D).trans hclass.symm
  have heq : J = I.comap q :=
    eq_comap_of_affine_pullback_class_of_degree_lt_gonality (X := X) (Y := Y) H hK hd I hI.isEffectiveCartier
      hdegI hJ hdegJ hclass'
  exact Subtype.ext (Subtype.ext heq)

variable {H : Over S}
  (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

private theorem abelHom_eq_of_affine_idealClass
    (hd : d < gonality K (pullback g f).functionField)
    (r : Over.mk g ⟶ H) {A : CommRingCat.{u}} (s : Spec A ⟶ Spec (.of K))
    (a : Over.mk (s ≫ g) ⟶ H)
    (h : abelIdealClass f (e.homEquiv a) = abelIdealClass f
      (e.homEquiv ((Over.homMk s rfl : Over.mk (s ≫ g) ⟶ Over.mk g) ≫ r))) :
    a = (Over.homMk s rfl : Over.mk (s ≫ g) ⟶ Over.mk g) ≫ r := by
  apply e.homEquiv.injective
  rw [e.homEquiv_comp] at h ⊢
  exact abelDivisor_eq_of_affine_fixed_class f g s hd (e.homEquiv r) (e.homEquiv a) h

private theorem abelHom_eq_of_locally_idealClass
    (hd : d < gonality K (pullback g f).functionField)
    (r : Over.mk g ⟶ H) {T : Over S} (s : T ⟶ Over.mk g) (a : T ⟶ H)
    (R : Sieve T) {U : Over S} (u : U ⟶ T) (hu : R u)
    (hclass : ∀ {V : Over S} (b : V ⟶ T), R b →
      abelIdealClass f (e.homEquiv (b ≫ a)) = abelIdealClass f (e.homEquiv (b ≫ s ≫ r))) :
    u ≫ a = u ≫ s ≫ r := by
  apply Over.OverMorphism.ext
  apply Scheme.hom_ext_of_forall_spec
  intro A i
  let si := i ≫ u.left ≫ s.left
  let V := Over.mk (si ≫ g)
  have hv : i ≫ U.hom = si ≫ g := by
    simp only [si, Category.assoc, show s.left ≫ g = T.hom from Over.w s, Over.w u]
  let v : V ⟶ U := Over.homMk i hv
  let t : V ⟶ Over.mk g := Over.homMk si rfl
  have ht : t ≫ r = (v ≫ u) ≫ s ≫ r := Over.OverMorphism.ext (by
    change si ≫ r.left = (i ≫ u.left) ≫ s.left ≫ r.left
    simp only [si, Category.assoc])
  have hc : abelIdealClass f (e.homEquiv ((v ≫ u) ≫ a)) =
      abelIdealClass f (e.homEquiv (t ≫ r)) :=
    (hclass (v ≫ u) (R.downward_closed hu v)).trans (congrArg (fun b ↦
      abelIdealClass f (e.homEquiv b)) ht.symm)
  have he : (v ≫ u) ≫ a = t ≫ r :=
    abelHom_eq_of_affine_idealClass f g e hd r si ((v ≫ u) ≫ a) hc
  have he' := congrArg Over.Hom.left (he.trans ht)
  change (i ≫ u.left) ≫ a.left = (i ≫ u.left) ≫ s.left ≫ r.left at he'
  simpa only [Over.comp_left, Category.assoc] using he'

variable [HasPicardScheme f]

/-- In a fibre of the actual Abel map over a field-valued point, a fixed divisor of degree
below gonality is the only divisor family lifting that point after any base change. -/
theorem abelHom_eq_of_fixed_class
    (hd : d < gonality K (pullback g f).functionField)
    (r : Over.mk g ⟶ H) {T : Over S} (s : T ⟶ Over.mk g) (a : T ⟶ H)
    (ha : a ≫ effectiveDivisorAbelMorphism f e = (s ≫ r) ≫ effectiveDivisorAbelMorphism f e) :
    a = s ≫ r := by
  let L := abelIdealClass f (e.homEquiv a)
  let M := abelIdealClass f (e.homEquiv (s ≫ r))
  let R := pullbackClassEqualitySieve f L⁻¹ M⁻¹
  have hab : effectiveDivisorPicardClass f (e.homEquiv a) =
      effectiveDivisorPicardClass f (e.homEquiv (s ≫ r)) := by
    rw [← homEquiv_comp_effectiveDivisorAbelMorphism, ← homEquiv_comp_effectiveDivisorAbelMorphism, ha]
  have hR : R ∈ (Scheme.fppfTopology.over S) T :=
    exists_fppf_cover_pullback_class_eq f L⁻¹ M⁻¹ hab
  have hclass {U : Over S} (u : U ⟶ T) (hu : R u) :
      abelIdealClass f (e.homEquiv (u ≫ a)) = abelIdealClass f (e.homEquiv (u ≫ s ≫ r)) := by
    have h : LineBundleClass.pullback ((Over.pullback f).map u).left L⁻¹ =
        LineBundleClass.pullback ((Over.pullback f).map u).left M⁻¹ := hu
    rw [LineBundleClass.pullback_inv, LineBundleClass.pullback_inv] at h
    have h' := inv_injective h
    simpa only [L, M, abelIdealClass_map, e.homEquiv_comp] using h'
  have hsep : Presieve.IsSheaf (Scheme.fppfTopology.over S) (yoneda.obj H) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  refine (hsep R hR).isSeparatedFor.ext (t₁ := a) (t₂ := s ≫ r) ?_
  intro U u hu
  exact abelHom_eq_of_locally_idealClass f g e hd r s a R u hu hclass

end FieldCurve

#print axioms abelDivisor_eq_of_affine_fixed_class
#print axioms abelHom_eq_of_fixed_class

end

end GonalityDensity

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {S C : Scheme.{u}} (f : C ⟶ S) [IsProper f] [RelativeDimensionLE 1 f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] [HasPicardScheme f]
  {d : ℕ} {H : Over S}
  (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

private theorem overAbelHom_eq_of_fixed_class
    {K : Type u} [Field K] (p : Spec (.of K) ⟶ (picardScheme f).left)
    (hd : letI : (pullback (p ≫ (picardScheme f).hom) f).Over (Spec (.of K)) :=
        ⟨pullback.fst _ _⟩
      letI : IsIntegral (pullback (p ≫ (picardScheme f).hom) f) :=
        GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst _ _)
      d < gonality K (pullback (p ≫ (picardScheme f).hom) f).functionField)
    (r : Spec (.of K) ⟶ H.left) (hr : r ≫ (effectiveDivisorAbelMorphism f e).left = p)
    {T : Scheme.{u}} (s : T ⟶ Spec (.of K)) (a : T ⟶ H.left)
    (ha : a ≫ (effectiveDivisorAbelMorphism f e).left = s ≫ p) : a = s ≫ r := by
  let β := effectiveDivisorAbelMorphism f e
  let g := p ≫ (picardScheme f).hom
  let T' := Over.mk (s ≫ g)
  let r' : Over.mk g ⟶ H := Over.homMk r (by
    change r ≫ H.hom = p ≫ (picardScheme f).hom
    rw [← Over.w β, ← Category.assoc, hr])
  let s' : T' ⟶ Over.mk g := Over.homMk s rfl
  let a' : T' ⟶ H := Over.homMk a (by
    change a ≫ H.hom = s ≫ p ≫ (picardScheme f).hom
    rw [← Over.w β, ← Category.assoc, ha, Category.assoc])
  have hA : a' ≫ β = (s' ≫ r') ≫ β := Over.OverMorphism.ext (by
    change a ≫ β.left = (s ≫ r) ≫ β.left
    rw [ha, Category.assoc, hr])
  exact congrArg Over.Hom.left (abelHom_eq_of_fixed_class f g e hd r' s' a' hA)

/-- The scheme-theoretic fibre of the Abel map at an algebraically closed point is a
closed immersion into the base point when the degree is below gonality. -/
theorem isClosedImmersion_abelFiber_of_degree_lt_gonality
    [IsProper (effectiveDivisorAbelMorphism f e).left]
    {K : Type u} [Field K] [IsAlgClosed K] (p : Spec (.of K) ⟶ (picardScheme f).left)
    (hd : letI : (pullback (p ≫ (picardScheme f).hom) f).Over (Spec (.of K)) :=
        ⟨pullback.fst _ _⟩
      letI : IsIntegral (pullback (p ≫ (picardScheme f).hom) f) :=
        GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst _ _)
      d < gonality K (pullback (p ≫ (picardScheme f).hom) f).functionField) :
    IsClosedImmersion (pullback.snd (effectiveDivisorAbelMorphism f e).left p) := by
  let β := (effectiveDivisorAbelMorphism f e).left
  let π := pullback.snd β p
  let ι := pullback.fst β p
  change IsClosedImmersion π
  by_cases h : IsEmpty ↥(pullback β p)
  · let _ := h
    infer_instance
  · obtain ⟨z⟩ := not_isEmpty_iff.mp h
    have : LocallyOfFiniteType π := inferInstanceAs (LocallyOfFiniteType (pullback.snd β p))
    obtain ⟨q, hq, -⟩ := IsLocallyClosed.exists_rationalPoint_mem
      (isOpen_univ.isLocallyClosed) π ⟨z, Set.mem_univ z⟩
    let r := q ≫ ι
    have hr : r ≫ β = p := by
      change (q ≫ pullback.fst β p) ≫ β = p
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact hq ▸ Category.id_comp p
    have huniq {T : Scheme.{u}} (a : T ⟶ pullback β p) : a ≫ ι = (a ≫ π) ≫ r := by
      apply overAbelHom_eq_of_fixed_class f e p hd r hr
      change (a ≫ pullback.fst β p) ≫ β = (a ≫ pullback.snd β p) ≫ p
      rw [Category.assoc, pullback.condition, Category.assoc]
    have hmono : Mono π := ⟨fun a b hab ↦
      pullback.hom_ext ((huniq a).trans ((congrArg (· ≫ r) hab).trans (huniq b).symm)) hab⟩
    exact (IsClosedImmersion.iff_isProper_and_mono π).mpr
      ⟨inferInstanceAs (IsProper (pullback.snd β p)), hmono⟩

omit [IsProper f] [RelativeDimensionLE 1 f] [SmoothOfRelativeDimension 1 f] [HasPicardScheme f] in
private theorem gonality_pullback_symmetry
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) :
    letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
    letI : (pullback f g).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
    letI : IsIntegral (pullback g f) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst _ _)
    letI : IsIntegral (pullback f g) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)
    gonality K (pullback g f).functionField = gonality K (pullback f g).functionField := by
  let _ : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  let _ : (pullback f g).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  have : IsIntegral (pullback g f) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst _ _)
  have : IsIntegral (pullback f g) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)
  let i := (pullbackSymmetry g f).hom
  have : IsIso i := inferInstanceAs (IsIso (pullbackSymmetry g f).hom)
  have : i.IsOver (Spec (.of K)) := ⟨pullbackSymmetry_hom_comp_snd _ _⟩
  let E : (pullback f g).functionField ≃ₐ[K] (pullback g f).functionField :=
    AlgEquiv.ofRingEquiv (f := i.functionFieldEquiv) (i.functionFieldMap_algebraMap K)
  exact E.gonality_eq.symm

/-- The geometric fibre of the represented Abel morphism is a closed immersion
when the divisor degree is below the gonality over that geometric point. -/
theorem isClosedImmersion_abelGeometricFiber_of_degree_lt_gonality
    [IsProper (effectiveDivisorAbelMorphism f e).left]
    (y : (picardScheme f).left)
    (hd : let g := (residueFieldExtension y ≫ (picardScheme f).left.fromSpecResidueField y) ≫
          (picardScheme f).hom
      letI : (pullback f g).Over (Spec (.of (geometricResidueField y))) := ⟨pullback.snd _ _⟩
      letI : IsIntegral (pullback f g) :=
        GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)
      d < gonality (geometricResidueField y) (pullback f g).functionField) :
    IsClosedImmersion (geometricFiberMap (effectiveDivisorAbelMorphism f e).left y) := by
  let β := (effectiveDivisorAbelMorphism f e).left
  let p := residueFieldExtension y ≫ (picardScheme f).left.fromSpecResidueField y
  have h : IsClosedImmersion (pullback.snd β p) :=
    isClosedImmersion_abelFiber_of_degree_lt_gonality f e p (by
      rw [gonality_pullback_symmetry]
      exact hd)
  let i := pullbackLeftPullbackSndIso β ((picardScheme f).left.fromSpecResidueField y)
    (residueFieldExtension y)
  have hi : i.hom ≫ pullback.snd β p = geometricFiberMap β y :=
    pullbackLeftPullbackSndIso_hom_snd _ _ _
  exact hi ▸ (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    i.hom (pullback.snd β p)).mpr h

section OverField

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (π : X ⟶ Spec (.of k)) [IsProper π] [RelativeDimensionLE 1 π]
  [SmoothOfRelativeDimension 1 π] [GeometricallyIntegral π] [HasPicardScheme π]
  {D : Over (Spec (.of k))} [IsProper D.hom] [IsSeparated (picardScheme π).hom]
  (a : (relativeEffectiveCartierDegreeSubfunctor π d).toFunctor.RepresentableBy D)

local instance (y : (picardScheme π).left) :
    (curveOverGeometricPoint π (picardScheme π).hom y).Over
      (Spec (.of (geometricResidueField y))) := ⟨pullback.snd _ _⟩

local instance (y : (picardScheme π).left) :
    IsIntegral (curveOverGeometricPoint π (picardScheme π).hom y) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)

/-- The represented degree-`d` Abel morphism of a smooth proper geometrically integral curve
is a closed immersion if `d` is below gonality on all geometric fibres. -/
theorem isClosedImmersion_effectiveDivisorAbelMorphism_of_degree_lt_gonality
    (hgon : ∀ y : (picardScheme π).left, d < gonality (geometricResidueField y)
      (curveOverGeometricPoint π (picardScheme π).hom y).functionField) :
    IsClosedImmersion (effectiveDivisorAbelMorphism π a).left := by
  let β := effectiveDivisorAbelMorphism π a
  have : IsProper (β.left ≫ (picardScheme π).hom) :=
    Over.w β ▸ inferInstanceAs (IsProper D.hom)
  have : IsProper β.left := IsProper.of_comp _ (picardScheme π).hom
  refine isClosedImmersion_of_geometricFibres β.left (fun y ↦ ?_)
  exact isClosedImmersion_abelGeometricFiber_of_degree_lt_gonality π a y (hgon y)

end OverField

#print axioms isClosedImmersion_abelFiber_of_degree_lt_gonality
#print axioms isClosedImmersion_abelGeometricFiber_of_degree_lt_gonality
#print axioms isClosedImmersion_effectiveDivisorAbelMorphism_of_degree_lt_gonality

end

end GonalityDensity
