import DensityPicardSectionPreimmersion
import DensityPicardGeometricDivisorEffectivity
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor

/-!
# Detecting the identity of the Picard scheme on field tests

On an algebraically closed field test, a degree-zero Picard class is
zero exactly when its representing line bundle has a nonzero section.
A field-valued point in the range of the group identity is the identity
point in the functor of points.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules
open Module (finrank)
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

section Field

variable {S X : Scheme.{u}} (f : X ⟶ S)
  {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)

local notation "B" => Over.mk s
local notation "Y" => pullback s f

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- Over an algebraically closed field test, the zero Picard class is
represented exactly by the trivial line bundles. -/
theorem lineBundlePicardClass_eq_zero_iff_of_isAlgClosed (L : InvertibleSheaf Y) :
    lineBundlePicardClass f (T := B) L = 0 ↔ LineBundleClass.mk L = 1 := by
  let φ := (relativePicardToFppfSheaf f).app (op B)
  have hφ : Function.Injective φ := (relativePicardToFppfSheaf_app_bijective_of_isAlgClosed f s).1
  constructor
  · intro h
    have h0 : relativePicardAddPresheafMk f (op B) (LineBundleClass.mk L) = 0 := by
      apply hφ
      change lineBundlePicardClass f (T := B) L = φ 0
      rw [map_zero, h]
    obtain ⟨a, ha⟩ := (relativePicardAddPresheafMk_eq_zero_iff f (op B)
      (LineBundleClass.mk L)).mp h0
    have ha₁ : a = 1 := @Subsingleton.elim (LineBundleClass (Spec (.of K))) inferInstance _ _
    rw [ha₁, map_one] at ha
    exact ha.symm
  · intro h
    rw [lineBundlePicardClass, h, relativePicardAddPresheafMk_one, map_zero]

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A degree-zero class represented by a line bundle over an algebraically
closed field is zero exactly when its zeroth cohomology is nonzero. -/
theorem lineBundlePicardClass_eq_zero_iff_finrank_cohomology_zero_pos
    (L : InvertibleSheaf Y)
    (hL : lineBundlePicardClass f (T := B) L ∈ (relativePicardDegreeFppfSubfunctor f 0).obj (op B)) :
    let _ : (Y).Over (Spec (.of K)) := ⟨pullback.fst s f⟩
    lineBundlePicardClass f (T := B) L = 0 ↔ 0 < finrank K (Cohomology L.obj 0) := by
  let _ : (Y).Over (Spec (.of K)) := ⟨pullback.fst s f⟩
  let q := Y ↘ Spec (.of K)
  have hbase : IsPullback (pullback.snd s f) q f s := (IsPullback.of_hasPullback s f).flip
  have : IsProper q := MorphismProperty.of_isPullback hbase inferInstance
  have : SmoothOfRelativeDimension 1 q := MorphismProperty.of_isPullback hbase inferInstance
  have : GeometricallyIntegral q := MorphismProperty.of_isPullback hbase inferInstance
  have : IsIntegral (Y) := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial Y).obj 0) :=
    finiteDimensional_cohomology_zero_trivial_of_universallyClosed K Y
  have hgeom : relativePicardFppfSheafFiberDegree f (T := op B) (𝟙 (Spec (.of K)))
      (lineBundlePicardClass f (T := B) L) = 0 := hL K (𝟙 (Spec (.of K)))
  have hdeg : L.eulerDegree K = 0 := by
    rw [lineBundlePicardClass, relativePicardFppfSheafFiberDegree_toFppfSheaf,
      relativePicardFiberDegree_mk_eq_eulerDegree f s, LineBundleClass.eulerDegree_mk] at hgeom
    exact hgeom
  rw [lineBundlePicardClass_eq_zero_iff_of_isAlgClosed]
  constructor
  · intro h
    rw [← LineBundleClass.mk_trivial] at h
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp h
    rw [finrank_cohomology_congr K e 0, finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral]
    exact Nat.zero_lt_one
  · intro h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    have : Nontrivial (Cohomology L.obj 0) := Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨x, hx⟩ := exists_ne (0 : Cohomology L.obj 0)
    let v := cohomologyZeroEquiv L.obj x
    have hv : v ≠ 0 := by
      intro h
      apply hx
      apply (cohomologyZeroEquiv L.obj).injective
      exact h.trans (by rw [← cohomologyZeroBaseLinearEquiv_apply K Y]; exact (map_zero _).symm)
    exact (L.eulerDegree_eq_zero_iff_of_ne_zero K v hv).mp hdeg

end Field

section Unit

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] [HasPicardComponent f 0]

local notation "P" => picardComponent f 0
local notation "e₁" => η[P]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- A field point of the represented Picard component lies in the
topological identity section exactly when it represents the zero class. -/
theorem mem_range_picardComponent_one_iff {K : Type u} [Field K] {s : Spec (.of K) ⟶ S}
    (a : Over.mk s ⟶ P) :
    a.left (default : Spec (.of K)) ∈ Set.range (e₁).left ↔
      ((picardComponentRepresentableBy f 0).homEquiv a).val = 0 := by
  have heq : (e₁).left ≫ (P).hom = 𝟙 S := Over.w (e₁)
  have he : IsPreimmersion (e₁).left := isPreimmersion_of_section (P).hom _ heq
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_comp_eq_of_mem_range_preimmersion (e₁).left a.left h
    have hb' : b = s := by
      calc
        b = b ≫ 𝟙 S := (Category.comp_id b).symm
        _ = s := by rw [← heq, ← Category.assoc, hb, Over.w a]; rfl
    have ha : a = (1 : Over.mk s ⟶ P) := by
      apply Over.OverMorphism.ext
      rw [← hb, hb']
      rfl
    rw [ha, picardComponentRepresentableBy_homEquiv_one_val]
  · intro h
    have ha : a = (1 : Over.mk s ⟶ P) := by
      apply (picardComponentRepresentableBy f 0).homEquiv.injective
      exact Subtype.ext (h.trans (picardComponentRepresentableBy_homEquiv_one_val f _).symm)
    rw [ha]
    exact ⟨s (default : Spec (.of K)), rfl⟩

end Unit

#print axioms lineBundlePicardClass_eq_zero_iff_of_isAlgClosed
#print axioms lineBundlePicardClass_eq_zero_iff_finrank_cohomology_zero_pos
#print axioms mem_range_picardComponent_one_iff

end
end GonalityDensity
