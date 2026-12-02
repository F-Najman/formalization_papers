import DensityPicardUniformNonspecialOpen
import DensityPicardFibreGenusConstancy
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.FieldPoint
import TauCeti.AlgebraicGeometry.PicardFunctor.DegreeComponent

/-!
# Effective divisor representatives of high-degree geometric Picard classes

A geometric Picard class of degree at least the fibre genus has an
effective representative of the same degree, independently of existence
of a relative Picard scheme.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

section FieldDegree

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyIntegral (C ↘ Spec (.of k))]

local notation "c" => C ↘ Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- Over a field, the residue genus is the dimension of the first
cohomology of the entire curve. -/
theorem residueFibreGenus_eq_finrank_of_field (x : Spec (.of k)) :
    residueFibreGenus c x = finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  have : ConnectedSpace ↥C := GeometricallyConnected.connectedSpace_of_subsingleton c
  let K := (Spec (.of k)).residueField x
  obtain ⟨a, ha⟩ := Spec.map_surjective ((Spec (.of k)).fromSpecResidueField x)
  let : Algebra k K := a.hom.toAlgebra
  let _ := (c).fiberOverSpecResidueField x
  have ha' : Spec.algebraMap k K = (Spec (.of k)).fromSpecResidueField x := ha
  have h : IsPullback ((c).fiberι x) ((c).fiber x ↘ Spec (.of K)) c (Spec.algebraMap k K) := by
    rw [ha']
    exact IsPullback.of_hasPullback c ((Spec (.of k)).fromSpecResidueField x)
  exact finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth h

set_option backward.isDefEq.respectTransparency false in
omit [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] in
private theorem nontrivial_cohomology_zero_of_genus_le_degree (L : InvertibleSheaf C)
    (h : (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) ≤ L.eulerDegree k) :
    Nontrivial (Cohomology L.obj 0) := by
  rw [InvertibleSheaf.eulerDegree_eq_finrank_sub,
    finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral] at h
  have hfin : 0 < finrank k (Cohomology L.obj 0) := by omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfin)
  exact Module.nontrivial_of_finrank_eq_succ hn

end FieldDegree

section AbelMorphism

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

local notation "Pic" d => relativePicardDegreeFppfSubfunctor f d

set_option backward.isDefEq.respectTransparency false in
/-- The class of an effective divisor of relative rank `d` has Picard degree `d`. -/
theorem effectiveDivisorPicardClass_mem_degree {T : Over S} {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T)) :
    effectiveDivisorPicardClass f D ∈ (Pic d).obj (op T) :=
  relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_of_mem f D.property

end AbelMorphism

section Relative

variable {R : Type u} [CommRing R] {C : Scheme.{u}}
  [C.Over (Spec (.of R))] [IsProper (C ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "PicF" => (relativePicardFppfSheaf f)
local notation "Pic" d => relativePicardDegreeFppfSubfunctor f d

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- A geometric Picard class of degree at least the fibre genus has an
effective divisor representative of that degree. -/
theorem exists_effectiveDivisor_of_geometric_picardDegree
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) {d : ℕ}
    (hd : residueFibreGenus f (s default) ≤ d)
    (z : (PicF).obj.obj (op (Over.mk s))) (hz : z ∈ (Pic d).obj (op (Over.mk s))) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk s)),
      effectiveDivisorPicardClass f (T := Over.mk s) (d := d) D = z := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective s
  let : Algebra R K := a.hom.toAlgebra
  let s := Spec.algebraMap R K
  let Y := pullback s f
  let : Y.Over (Spec (.of K)) := ⟨pullback.fst s f⟩
  let q := Y ↘ Spec (.of K)
  have hbase : IsPullback (pullback.snd s f) q f s := (IsPullback.of_hasPullback s f).flip
  have : IsProper q := MorphismProperty.of_isPullback hbase inferInstance
  have : SmoothOfRelativeDimension 1 q := MorphismProperty.of_isPullback hbase inferInstance
  have : GeometricallyIntegral q := MorphismProperty.of_isPullback hbase inferInstance
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  obtain ⟨b, hb⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f s z
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective b
  rw [← hb] at hz
  have hgeom : relativePicardFppfSheafFiberDegree f (T := op (Over.mk s)) (𝟙 (Spec (.of K)))
      (lineBundlePicardClass f (T := Over.mk s) L) = (d : ℤ) :=
    hz K (𝟙 (Spec (.of K)))
  have hdeg : L.eulerDegree K = (d : ℤ) := by
    rw [lineBundlePicardClass, relativePicardFppfSheafFiberDegree_toFppfSheaf,
      relativePicardFiberDegree_mk_eq_eulerDegree f s, LineBundleClass.eulerDegree_mk] at hgeom
    exact hgeom
  have hgen : finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) = residueFibreGenus f (s default) :=
    (residueFibreGenus_eq_finrank_of_field (k := K) (C := Y) default).symm.trans
      (residueFibreGenus_eq_of_isPullback hbase default)
  have hle : (finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) : ℤ) ≤ L.eulerDegree K := by
    rw [hgen, hdeg]
    exact_mod_cast hd
  have : Nontrivial (Cohomology L.obj 0) := nontrivial_cohomology_zero_of_genus_le_degree L hle
  obtain ⟨D, hD⟩ := exists_degreeDivisor_of_fieldBase_section L d hdeg
  exact ⟨D, by
    rw [effectiveDivisorPicardClass_eq_associatedLineBundle, hD]
    exact hb⟩

end Relative

#print axioms residueFibreGenus_eq_finrank_of_field
#print axioms effectiveDivisorPicardClass_mem_degree
#print axioms exists_effectiveDivisor_of_geometric_picardDegree

end
end GonalityDensity
