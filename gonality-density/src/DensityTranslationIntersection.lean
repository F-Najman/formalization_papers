import DensityWeightedMixed
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.BaseChange
import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Numerical intersection in flat families

The surface intersection of two line bundles is constant in a flat projective family
over a connected affine Noetherian scheme.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace GonalityDensity

universe u

noncomputable section

open Scheme

/-- Projectivity over an affine base is preserved by arbitrary affine base change. -/
theorem isProjectiveOver_of_isPullbackSpecAlgebraMap
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    [Y.Over (Spec (.of S))] {f : Y ⟶ X}
    (hp : IsPullback f (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) : Y.IsProjectiveOver S := by
  obtain ⟨M, _, _, _, i, hi, hio⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  let t := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let p := TauCeti.SymmetricAlgebra.projToSpec R M
  let F := Over.homMk (U := Over.mk (X ↘ Spec (.of R))) (V := Over.mk p) i (by
    exact comp_over i (Spec (.of R)))
  let g : pullback (X ↘ Spec (.of R)) t ⟶ pullback p t := ((Over.pullback t).map F).left
  have : IsClosedImmersion g := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (Over.isPullback_pullback_map_left t F).flip hi
  let E : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] M)) ≅ pullback p t :=
    Proj.symmetricAlgebraBaseChangeIso R S M
  let j := hp.isoPullback.hom ≫ g ≫ E.inv
  have : IsClosedImmersion j := inferInstanceAs
    (IsClosedImmersion (hp.isoPullback.hom ≫ g ≫ E.inv))
  have hE : E.inv ≫ TauCeti.SymmetricAlgebra.projToSpec S (S ⊗[R] M) = pullback.snd p t := by
    rw [← Proj.toSpecCoeff_homogeneousSubmodule]
    exact Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff R S M
  have hg : g ≫ pullback.snd p t = pullback.snd (X ↘ Spec (.of R)) t := by
    simp [g]
  have : j.IsOver (Spec (.of S)) := ⟨by
    change j ≫ TauCeti.SymmetricAlgebra.projToSpec S (S ⊗[R] M) = Y ↘ Spec (.of S)
    simp only [j, Category.assoc, hE, hg]
    exact hp.isoPullback_hom_snd⟩
  exact ⟨⟨S ⊗[R] M, inferInstance, inferInstance, inferInstance, j, inferInstance, inferInstance⟩⟩

variable {R : Type u} [CommRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))]

private theorem flat_baseStalk_of_flat (x : X) : Module.Flat R (X.presheaf.stalk x) := by
  let f := X ↘ Spec (.of R)
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (TopologicalSpace.Opens.mem_top x)
  let s := (f.appLE ⊤ U (by simp)).hom
  let r := (Scheme.ΓSpecIso (.of R)).inv.hom
  let t := (X.presheaf.germ U x hx).hom
  have hs : s.Flat := f.flat_appLE (isAffineOpen_top (Spec (.of R))) hU _
  have hr : r.Flat := RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  let P := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization P.primeCompl (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
  have ht : t.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (X.presheaf.stalk x) P.primeCompl)
  have he : f.appLE ⊤ U (by simp) ≫ X.presheaf.germ U x hx =
      f.appTop ≫ X.presheaf.germ ⊤ x trivial := by
    unfold Scheme.Hom.appLE
    rw [Category.assoc, X.presheaf.germ_res]
    simp
  have hm : algebraMap R (X.presheaf.stalk x) = t.comp (s.comp r) := by
    ext z
    rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
      Scheme.Modules.baseRingToGlobalSections_apply]
    exact congr($(he.symm).hom ((Scheme.ΓSpecIso (.of R)).inv z))
  rw [← RingHom.flat_algebraMap_iff, hm]
  exact (hr.comp hs).comp ht

/-- The stalk of a line bundle on a flat family over an affine base is flat over the base. -/
theorem invertibleSheaf_flat_baseStalk (L : InvertibleSheaf X) (x : X) :
    Module.Flat R (L.obj.presheaf.stalk x) := by
  have : Module.Flat R (X.presheaf.stalk x) := flat_baseStalk_of_flat x
  have : Module.Free (X.presheaf.stalk x) (L.obj.presheaf.stalk x) :=
    Scheme.Modules.free_stalk_of_isInvertible L.obj x
  exact Module.Flat.trans R (X.presheaf.stalk x) (L.obj.presheaf.stalk x)

variable [IsNoetherianRing R] [X.IsProjectiveOver R]

/-- The actual residue-field fiber of a scheme over an affine base. -/
abbrev projectiveResidueFiber (p : PrimeSpectrum R) : Scheme :=
  pullback (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))

/-- The first projection from the actual residue-field fiber. -/
abbrev projectiveResidueFiberMap (p : PrimeSpectrum R) :
    projectiveResidueFiber (X := X) p ⟶ X :=
  pullback.fst (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))

/-- Constancy of the Euler characteristic of a line bundle on projective flat
fibers in a truncation range beyond the cohomological dimension. -/
theorem isLocallyConstant_lineBundle_eulerCharBelow_residueFiber
    (L : LineBundleClass X) (n : ℕ)
    (hvan : ∀ (p : PrimeSpectrum R) (F : (projectiveResidueFiber (X := X) p).Modules)
      [F.IsQuasicoherent] (m : ℕ), n ≤ m → Subsingleton (Cohomology F m)) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦
      LineBundleClass.eulerCharBelow p.asIdeal.ResidueField
        (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) p) L) n := by
  obtain ⟨F, rfl⟩ := LineBundleClass.mk_surjective L
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  have h :=
    isLocallyConstant_eulerCharBelow_fiber F.obj (invertibleSheaf_flat_baseStalk F)
      (fun _ ↦ inferInstance) n
      (fun p m hm ↦ hvan p _ m hm)
  simpa only [projectiveResidueFiberMap, LineBundleClass.pullback_mk,
    LineBundleClass.eulerCharBelow_mk, InvertibleSheaf.pullback_obj_obj] using h

/-- In a flat projective family of surfaces over a connected affine Noetherian base,
two line bundles have the same intersection number on any two actual residue fibers. -/
theorem classIntersectionNumber_residueFibers_eq_of_flat_family
    [PreconnectedSpace (PrimeSpectrum R)]
    (hvan : ∀ (p : PrimeSpectrum R) (F : (projectiveResidueFiber (X := X) p).Modules)
      [F.IsQuasicoherent] (m : ℕ), 3 ≤ m → Subsingleton (Cohomology F m))
    (L M : LineBundleClass X) (p q : PrimeSpectrum R) :
    Chow.classIntersectionNumber p.asIdeal.ResidueField (projectiveResidueFiber (X := X) p)
      (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) p) L)
      (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) p) M) =
    Chow.classIntersectionNumber q.asIdeal.ResidueField (projectiveResidueFiber (X := X) q)
      (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) q) L)
      (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) q) M) := by
  have h (T : LineBundleClass X) :=
    (isLocallyConstant_lineBundle_eulerCharBelow_residueFiber T 3 hvan).apply_eq_of_preconnectedSpace p q
  have h₁ := h 1
  simp only [LineBundleClass.pullback_one] at h₁
  simp only [Chow.classIntersectionNumber_eq, ← LineBundleClass.pullback_inv,
    ← LineBundleClass.pullback_mul, h₁, h]

/-- If all fibers of a flat projective family have dimension at most two, their
pairing is constant with no separate cohomology hypothesis. -/
theorem classIntersectionNumber_residueFibers_eq_of_flat_projective_family
    [PreconnectedSpace (PrimeSpectrum R)]
    (hdim : ∀ p : PrimeSpectrum R, topologicalKrullDim (projectiveResidueFiber (X := X) p) ≤ 2)
    (L M : LineBundleClass X) (p q : PrimeSpectrum R) :
    Chow.classIntersectionNumber p.asIdeal.ResidueField (projectiveResidueFiber (X := X) p)
      (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) p) L)
      (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) p) M) =
    Chow.classIntersectionNumber q.asIdeal.ResidueField (projectiveResidueFiber (X := X) q)
      (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) q) L)
      (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) q) M) := by
  apply classIntersectionNumber_residueFibers_eq_of_flat_family _ L M p q
  intro t F _ m hm
  let s := Spec.map (CommRingCat.ofHom (algebraMap R t.asIdeal.ResidueField))
  let f := X ↘ Spec (.of R)
  let : Scheme.Over (projectiveResidueFiber (X := X) t) (Spec (.of t.asIdeal.ResidueField)) :=
    ⟨pullback.snd f s⟩
  have : Scheme.IsProjectiveOver t.asIdeal.ResidueField (X := projectiveResidueFiber (X := X) t) :=
    isProjectiveOver_of_isPullbackSpecAlgebraMap (IsPullback.of_hasPullback f s)
  exact subsingleton_cohomology_of_projective_dim_le (K := t.asIdeal.ResidueField) 2 (hdim t) F hm

section ConstantFamily

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
  {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K]

local notation "d" => (Y ↘ Spec (CommRingCat.of K))
local notation "e" => (Spec.map (CommRingCat.ofHom (algebraMap K A)))
local notation "Tₛ" => (pullback e d : Scheme)

local instance constantFamilyOver : Scheme.Over Tₛ (Spec (.of A)) := ⟨pullback.fst e d⟩

private theorem affineParameter_section (φ : A →ₐ[K] K) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ e = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext z
  exact φ.commutes z

/-- Actual section into a constant family over an affine K-algebra,
associated to a K-rational parameter. -/
def constantFamilyRationalSection (φ : A →ₐ[K] K) : Y ⟶ Tₛ :=
  productFiber e d (Spec.map (CommRingCat.ofHom φ.toRingHom)) (affineParameter_section φ)

private theorem constantFamilyRationalSection_intersection_eq_residueFiber
    (L M : LineBundleClass Tₛ) (φ : A →ₐ[K] K) :
    let p : PrimeSpectrum A := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
    letI : p.asIdeal.IsPrime := p.isPrime
    Chow.classIntersectionNumber K Y (LineBundleClass.pullback (constantFamilyRationalSection φ) L)
      (LineBundleClass.pullback (constantFamilyRationalSection φ) M) =
    Chow.classIntersectionNumber p.asIdeal.ResidueField (projectiveResidueFiber (X := Tₛ) p)
      (LineBundleClass.pullback (projectiveResidueFiberMap (X := Tₛ) p) L)
      (LineBundleClass.pullback (projectiveResidueFiberMap (X := Tₛ) p) M) := by
  let p : PrimeSpectrum A := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have : p.asIdeal.IsPrime := p.isPrime
  let f := Tₛ ↘ Spec (.of A)
  let r := Spec.map (CommRingCat.ofHom (algebraMap A p.asIdeal.ResidueField))
  let j₀ := constantFamilyRationalSection (Y := Y) φ
  have hnonzero : p.asIdeal.primeCompl ≤ (IsUnit.submonoid K).comap φ := by
    intro t ht
    change φ t ≠ 0 at ht
    exact isUnit_iff_ne_zero.mpr ht
  let resMap := Ideal.ResidueField.liftₐ p.asIdeal φ le_rfl hnonzero
  let : Algebra p.asIdeal.ResidueField K := resMap.toRingHom.toAlgebra
  let u := Spec.map (CommRingCat.ofHom (algebraMap p.asIdeal.ResidueField K))
  have hu : u ≫ r = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    rw [← Spec.map_comp]
    congr 1
    ext t
    exact Ideal.ResidueField.liftₐ_algebraMap p.asIdeal φ le_rfl hnonzero t
  have hp0 : IsPullback j₀ d f (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    isPullback_productFiber e d _ (affineParameter_section φ)
  let j := pullback.lift j₀ (d ≫ u) (by rw [Category.assoc, hu]; exact hp0.w)
  let : Scheme.Over (pullback f r : Scheme.{u}) (Spec (.of p.asIdeal.ResidueField)) :=
    ⟨pullback.snd f r⟩
  have hp : IsPullback j d (projectiveResidueFiber (X := Tₛ) p ↘ Spec (.of p.asIdeal.ResidueField)) u := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f r) ?_ ?_ (IsPullback.of_hasPullback f r)
    · simpa only [j, pullback.lift_fst, hu] using hp0
    · change j ≫ pullback.snd f r = d ≫ u
      simp [j]
  have : Scheme.IsProjectiveOver A (X := Tₛ) :=
    isProjectiveOver_of_isPullbackSpecAlgebraMap (IsPullback.of_hasPullback e d).flip
  have : Scheme.IsProjectiveOver p.asIdeal.ResidueField (X := projectiveResidueFiber (X := Tₛ) p) :=
    isProjectiveOver_of_isPullbackSpecAlgebraMap (R := A) (X := Tₛ)
      (Y := projectiveResidueFiber (X := Tₛ) p) (IsPullback.of_hasPullback f r)
  have : CompactSpace (projectiveResidueFiber (X := Tₛ) p) :=
    QuasiCompact.compactSpace_of_compactSpace
      (projectiveResidueFiber (X := Tₛ) p ↘ Spec (.of p.asIdeal.ResidueField))
  have : QuasiSeparatedSpace (projectiveResidueFiber (X := Tₛ) p) :=
    quasiSeparatedSpace_of_quasiSeparated
      (projectiveResidueFiber (X := Tₛ) p ↘ Spec (.of p.asIdeal.ResidueField))
  have heq := Chow.classIntersectionNumber_pullback hp
    (LineBundleClass.pullback (projectiveResidueFiberMap (X := Tₛ) p) L)
    (LineBundleClass.pullback (projectiveResidueFiberMap (X := Tₛ) p) M)
  have hJ : j ≫ projectiveResidueFiberMap (X := Tₛ) p = j₀ := by
    change j ≫ pullback.fst f r = j₀
    simp [j]
  simpa only [LineBundleClass.pullback_comp, hJ] using heq

/-- Intersections of actual line bundles restricted at different K-rational
parameters of a connected affine scheme are constant on a fixed projective surface. -/
theorem classIntersectionNumber_equivalent_rational_sections
    [IsNoetherianRing A] [PreconnectedSpace (PrimeSpectrum A)] (hdim : topologicalKrullDim Y ≤ 2)
    (L M : LineBundleClass Tₛ) (φ ψ : A →ₐ[K] K) :
    Chow.classIntersectionNumber K Y (LineBundleClass.pullback (constantFamilyRationalSection φ) L)
      (LineBundleClass.pullback (constantFamilyRationalSection φ) M) =
    Chow.classIntersectionNumber K Y (LineBundleClass.pullback (constantFamilyRationalSection ψ) L)
      (LineBundleClass.pullback (constantFamilyRationalSection ψ) M) := by
  have : Scheme.IsProjectiveOver A (X := Tₛ) :=
    isProjectiveOver_of_isPullbackSpecAlgebraMap (IsPullback.of_hasPullback e d).flip
  have : Flat d := inferInstance
  have : Flat (Tₛ ↘ Spec (.of A)) := inferInstanceAs (Flat (pullback.fst e d))
  have : RelativeDimensionLE 2 d := (relativeDimensionLE_iff_of_field _).mpr hdim
  have : RelativeDimensionLE 2 (Tₛ ↘ Spec (.of A)) :=
    RelativeDimensionLE.of_isPullback (IsPullback.of_hasPullback e d).flip
  have hd (p : PrimeSpectrum A) : topologicalKrullDim (projectiveResidueFiber (X := Tₛ) p) ≤ 2 := by
    let s := Spec.map (CommRingCat.ofHom (algebraMap A p.asIdeal.ResidueField))
    have hs : RelativeDimensionLE 2 (pullback.snd (Tₛ ↘ Spec (.of A)) s) := inferInstance
    exact (relativeDimensionLE_iff_of_field _).mp hs
  rw [constantFamilyRationalSection_intersection_eq_residueFiber L M φ,
    constantFamilyRationalSection_intersection_eq_residueFiber L M ψ]
  exact classIntersectionNumber_residueFibers_eq_of_flat_projective_family hd L M _ _

section Translation

open MonoidalCategory CartesianMonoidalCategory MonObj TauCeti

variable {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
  (G : Over (Spec (.of K))) [GrpObj G]
  (j : Y ⟶ pullback c G.hom)
  (hj : j ≫ pullback.fst c G.hom ≫ c = Y ↘ Spec (.of K))
  (t : Spec (.of A) ⟶ G.left)
  (ht : t ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap K A)))

private def groupFamilyOver : Over (Spec (.of K)) :=
  Over.mk (pullback.snd e d ≫ d)

private def familyParameterOver : groupFamilyOver (A := A) (Y := Y) ⟶ G :=
  Over.homMk (pullback.fst e d ≫ t) (by
    simp only [Category.assoc, ht, groupFamilyOver, Over.mk_hom]
    exact pullback.condition)

private def familyGroupCoordinateOver : groupFamilyOver (A := A) (Y := Y) ⟶ G :=
  Over.homMk (pullback.snd e d ≫ j ≫ pullback.snd c G.hom) (by
    change pullback.snd e d ≫ j ≫ pullback.snd c G.hom ≫ G.hom = pullback.snd e d ≫ d
    rw [← pullback.condition, hj])

/-- The actual family map (a,y) ↦ (pr₁ j(y), a · pr₂ j(y)), where a ranges over
an affine scheme mapping to the group. -/
def productGroupTranslationFamily : Tₛ ⟶ pullback c G.hom :=
  pullback.lift (pullback.snd e d ≫ j ≫ pullback.fst c G.hom)
    ((familyParameterOver (Y := Y) G t ht) * (familyGroupCoordinateOver c G j hj)).left (by
      rw [Category.assoc, Category.assoc, hj]
      exact (Over.w ((familyParameterOver (Y := Y) G t ht) *
        (familyGroupCoordinateOver c G j hj))).symm)

/-- The K-rational group point corresponding to a K-rational affine parameter. -/
def groupPointOfAffineParameter (φ : A →ₐ[K] K) : 𝟙_ (Over (Spec (.of K))) ⟶ G :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ t) (by
    change (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ t) ≫ G.hom = 𝟙 _
    rw [Category.assoc, ht, affineParameter_section])

/-- Translate the group coordinate of the product by an actual rational group point. -/
def productGroupTranslation (a : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    pullback c G.hom ⟶ pullback c G.hom :=
  productEndomorphism c G.hom (𝟙 C) (leftTranslation a).hom.left
    (Category.id_comp c) (Over.w _)

omit [Y.IsProjectiveOver K] in
/-- Specialization of the group-law family at a K-rational affine parameter
is the corresponding actual translation of the product. -/
theorem constantFamilySection_comp_productGroupTranslationFamily (φ : A →ₐ[K] K) :
    constantFamilyRationalSection (Y := Y) φ ≫ productGroupTranslationFamily c G j hj t ht =
      j ≫ productGroupTranslation c G (groupPointOfAffineParameter G t ht φ) := by
  let S : Over (Spec (.of K)) := Over.mk d
  let F : Over (Spec (.of K)) := groupFamilyOver (A := A) (Y := Y)
  let s : S ⟶ F := Over.homMk (constantFamilyRationalSection (Y := Y) φ) (by
    simp [S, F, groupFamilyOver, constantFamilyRationalSection, productFiber])
  let a := groupPointOfAffineParameter G t ht φ
  let α := familyParameterOver (Y := Y) G t ht
  let β := familyGroupCoordinateOver (A := A) c G j hj
  have hparam : s ≫ α = toUnit S ≫ a := by
    ext1
    change constantFamilyRationalSection (Y := Y) φ ≫ pullback.fst e d ≫ t = _
    have hu : (toUnit S).left = d := by
      simp [S]
    simp [constantFamilyRationalSection, productFiber, a, groupPointOfAffineParameter, hu]
  have hcoord : (s ≫ β).left = j ≫ pullback.snd c G.hom := by
    change constantFamilyRationalSection (Y := Y) φ ≫ pullback.snd e d ≫ j ≫
      pullback.snd c G.hom = _
    simp [constantFamilyRationalSection, productFiber]
  have hleft : productGroupTranslationFamily c G j hj t ht ≫ pullback.fst c G.hom =
      pullback.snd e d ≫ j ≫ pullback.fst c G.hom := by
    unfold productGroupTranslationFamily
    exact pullback.lift_fst _ _ _
  have hright : productGroupTranslationFamily c G j hj t ht ≫ pullback.snd c G.hom =
      (α * β).left := by
    unfold productGroupTranslationFamily
    exact pullback.lift_snd _ _ _
  have hTrFst : productGroupTranslation c G a ≫ pullback.fst c G.hom =
      pullback.fst c G.hom := by
    simp [productGroupTranslation, productEndomorphism]
  have hTrSnd : productGroupTranslation c G a ≫ pullback.snd c G.hom =
      pullback.snd c G.hom ≫ (leftTranslation a).hom.left := by
    simp [productGroupTranslation, productEndomorphism]
  apply pullback.hom_ext
  · rw [Category.assoc, hleft, Category.assoc, hTrFst]
    simp [constantFamilyRationalSection, productFiber]
  · rw [Category.assoc, hright, Category.assoc, hTrSnd]
    have hh := congrArg (fun v : S ⟶ G ↦ v.left)
      (calc
        s ≫ (α * β) = (s ≫ α) * (s ≫ β) := MonObj.comp_mul _ _ _
        _ = (s ≫ β) ≫ (leftTranslation a).hom := by rw [hparam, comp_leftTranslation_hom])
    simp only [Over.comp_left] at hh
    have hcoord' : s.left ≫ β.left = j ≫ pullback.snd c G.hom := hcoord
    rw [hcoord', Category.assoc] at hh
    exact hh

include hj in
/-- Translating the group coordinate of a product preserves all intersections
against the given section, for rational translations parametrized in a single
connected affine piece of the group. -/
theorem classIntersectionNumber_productTranslation_eq_of_affine_parameters
    [IsNoetherianRing A] [PreconnectedSpace (PrimeSpectrum A)]
    (hdim : topologicalKrullDim Y ≤ 2)
    (L M : LineBundleClass (pullback c G.hom)) (φ ψ : A →ₐ[K] K) :
    Chow.classIntersectionNumber K Y (LineBundleClass.pullback j L)
      (LineBundleClass.pullback (j ≫ productGroupTranslation c G
        (groupPointOfAffineParameter G t ht φ)) M) =
    Chow.classIntersectionNumber K Y (LineBundleClass.pullback j L)
      (LineBundleClass.pullback (j ≫ productGroupTranslation c G
        (groupPointOfAffineParameter G t ht ψ)) M) := by
  have h := classIntersectionNumber_equivalent_rational_sections hdim
    (LineBundleClass.pullback (pullback.snd e d ≫ j) L)
    (LineBundleClass.pullback (productGroupTranslationFamily c G j hj t ht) M) φ ψ
  have hfixed (σ : A →ₐ[K] K) :
      constantFamilyRationalSection σ ≫ pullback.snd e d ≫ j = j := by
    simp [constantFamilyRationalSection, productFiber]
  simpa only [LineBundleClass.pullback_comp, hfixed,
    constantFamilySection_comp_productGroupTranslationFamily c G j hj t ht] using h

include hj in
/-- On an integral projective group scheme, every two rational translations
give the same intersection against the fixed projective surface section. -/
theorem classIntersectionNumber_productTranslation_eq
    [IsIntegral G.left]
    (hProjG : @Scheme.IsProjectiveOver K _ G.left ⟨G.hom⟩)
    (hdim : topologicalKrullDim Y ≤ 2)
    (L M : LineBundleClass (pullback c G.hom))
    (x z : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    Chow.classIntersectionNumber K Y (LineBundleClass.pullback j L)
      (LineBundleClass.pullback (j ≫ productGroupTranslation c G x) M) =
    Chow.classIntersectionNumber K Y (LineBundleClass.pullback j L)
      (LineBundleClass.pullback (j ≫ productGroupTranslation c G z) M) := by
  classical
  let : Scheme.Over G.left (Spec (.of K)) := ⟨G.hom⟩
  let : G.left.IsProjectiveOver K := hProjG
  let w : Spec (.of K) := IsLocalRing.closedPoint K
  let pts : Set G.left := {x.left w, z.left w}
  have hf : pts.Finite := by simp [pts]
  obtain ⟨U, hU, hMem, -⟩ := G.left.exists_isAffineOpen_superset_of_isProjectiveOver K
    (W := ⊤) hf (by simp)
  let R := ↥Γ(G.left, U)
  let : Algebra K R := G.hom.sectionsAlgebra U
  let chart : Spec (.of R) ⟶ G.left := hU.fromSpec
  have hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap K R)) :=
    G.hom.fromSpec_toSpec hU
  have : chart.IsOver (Spec (.of K)) := ⟨hchart⟩
  have : IsOpenImmersion chart := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian
    (G.left ↘ Spec (.of K))
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Nonempty (Spec (.of R)) := by
    have hp : x.left w ∈ Set.range chart := by
      rw [show Set.range chart = U from hU.range_fromSpec]
      exact hMem (by simp [pts])
    obtain ⟨r, _⟩ := hp
    exact ⟨r⟩
  have : IrreducibleSpace (PrimeSpectrum R) := chart.isOpenEmbedding.irreducibleSpace
  have represent (a : 𝟙_ (Over (Spec (.of K))) ⟶ G) (ha : a.left w ∈ U) :
      ∃ φ : R →ₐ[K] K, groupPointOfAffineParameter G chart hchart φ = a := by
    let q : Spec (.of K) ⟶ G.left := a.left
    have : q.IsOver (Spec (.of K)) := ⟨by
      change q ≫ G.hom = Spec (.of K) ↘ Spec (.of K)
      rw [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      exact Over.w a⟩
    have hrange : Set.range q ⊆ Set.range chart := by
      rintro _ ⟨s, rfl⟩
      rw [show Set.range chart = U from hU.range_fromSpec, Subsingleton.elim s w]
      exact ha
    obtain ⟨φ, hφ, -⟩ := existsUnique_spec_map_comp_eq_of_range_subset
      (R := K) (A := R) (B := K) chart q hrange
    exact ⟨φ, by ext1; exact hφ⟩
  obtain ⟨φ, rfl⟩ := represent x (hMem (by simp [pts]))
  obtain ⟨ψ, rfl⟩ := represent z (hMem (by simp [pts]))
  exact classIntersectionNumber_productTranslation_eq_of_affine_parameters
    c G j hj chart hchart hdim L M φ ψ

@[simp]
theorem productGroupTranslation_one :
    productGroupTranslation c G (1 : 𝟙_ (Over (Spec (.of K))) ⟶ G) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [productGroupTranslation, productEndomorphism]
  · simp [productGroupTranslation, productEndomorphism, leftTranslation_hom]

include hj in
/-- A proper translate proves nonnegativity of the weighted self-intersection.
The translated class is compared by the group-law family on a common affine
open containing the identity and the chosen translate. -/
theorem weightedEulerIntersectionNumber_self_nonneg_of_proper_group_translate
    [IsIntegral G.left]
    (hProjG : @Scheme.IsProjectiveOver K _ G.left ⟨G.hom⟩)
    (hdim : topologicalKrullDim Y ≤ 2)
    (projectiveAmbient : @Scheme.IsProjectiveOver K _ (pullback c G.hom)
      ⟨pullback.fst c G.hom ≫ c⟩)
    (H : LineBundleClass (pullback c G.hom)) (n : ℕ)
    (flag : HasPolarizedCartierFlag H j n)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ G)
    {I : (pullback c G.hom : Scheme.{u}).IdealSheafData} (hI : I.IsEffectiveCartier)
    (hOriginal : (I.comap j).IsEffectiveCartier)
    (hCut : topologicalKrullDim (I.comap j).subscheme ≤ 1)
    (hTranslated : (I.comap (j ≫ productGroupTranslation c G
      x)).IsEffectiveCartier)
    (hProper : ((I.comap (j ≫ productGroupTranslation c G
      x)).comap (I.comap j).subschemeι).IsEffectiveCartier) :
    let Z := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    0 ≤ @weightedEulerIntersectionNumber K _ (pullback c G.hom)
      ⟨pullback.fst c G.hom ≫ c⟩ projectiveAmbient H Z Z n := by
  let Xₛ := (pullback c G.hom : Scheme)
  let : Scheme.Over Xₛ (Spec (.of K)) := ⟨pullback.fst c G.hom ≫ c⟩
  let : Scheme.IsProjectiveOver K (X := Xₛ) := projectiveAmbient
  have : j.IsOver (Spec (.of K)) := ⟨hj⟩
  let Z := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  let j' := j ≫ productGroupTranslation c G x
  have hEq := classIntersectionNumber_productTranslation_eq c G j hj hProjG hdim Z Z 1 x
  rw [productGroupTranslation_one, Category.comp_id] at hEq
  change 0 ≤ weightedEulerIntersectionNumber K H Z Z n
  rw [← flag.classIntersectionNumber_eq_weightedEuler hdim, hEq]
  change 0 ≤ Chow.classIntersectionNumber K Y
    (LineBundleClass.pullback j Z) (LineBundleClass.pullback j' Z)
  dsimp only [Z]
  rw [LineBundleClass.pullback_inv, LineBundleClass.pullback_inv,
    hI.pullback_mk_toInvertibleSheaf hOriginal, hI.pullback_mk_toInvertibleSheaf hTranslated,
    classIntersectionNumber_eq_weightedLengths_of_cartier_intersection hOriginal hCut
      hTranslated hProper]
  apply finsum_nonneg
  intro y
  unfold weightedSurfaceStalkOrder
  positivity

end Translation

end ConstantFamily

end

end GonalityDensity

#print axioms GonalityDensity.isLocallyConstant_lineBundle_eulerCharBelow_residueFiber
#print axioms GonalityDensity.classIntersectionNumber_residueFibers_eq_of_flat_family

#print axioms GonalityDensity.isProjectiveOver_of_isPullbackSpecAlgebraMap
#print axioms GonalityDensity.classIntersectionNumber_residueFibers_eq_of_flat_projective_family

#print axioms GonalityDensity.classIntersectionNumber_equivalent_rational_sections

#print axioms GonalityDensity.classIntersectionNumber_productTranslation_eq_of_affine_parameters

#print axioms GonalityDensity.weightedEulerIntersectionNumber_self_nonneg_of_proper_group_translate

#print axioms GonalityDensity.classIntersectionNumber_productTranslation_eq
