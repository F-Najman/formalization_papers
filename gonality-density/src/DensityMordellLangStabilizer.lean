import DensityMordellLangSubgroup
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Closed translation stabilizers

For a closed subset with dense rational points, one can test whether a rational
translation preserves the subset by testing the translates of its rational
points. This realizes the stabilizing translations as the rational points of a
reduced closed subgroup of the ambient abelian variety. Over an algebraically
closed field the density hypothesis follows from the Jacobson property.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] (J : AbelianVariety k)

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "Jpt" => (𝟙_ (Over B) ⟶ G)

/-- The image of a subset of an abelian variety under translation by a section. -/
def rationalTranslate (a : Jpt) (Z : Set J.toScheme) : Set J.toScheme :=
  (leftTranslation a).hom.left '' Z

private theorem rationalTranslate_one (Z : Set J.toScheme) :
    rationalTranslate J 1 Z = Z := by
  have h : (leftTranslation (1 : Jpt)).hom = 𝟙 G := by
    rw [leftTranslation_hom, MonObj.comp_one, _root_.one_mul]
  simp [rationalTranslate, h]

private theorem rationalTranslate_mul (a b : Jpt) (Z : Set J.toScheme) :
    rationalTranslate J (a * b) Z = rationalTranslate J a (rationalTranslate J b Z) := by
  have h : (leftTranslation (a * b)).hom =
      (leftTranslation b).hom ≫ (leftTranslation a).hom := by
    rw [comp_leftTranslation_hom, leftTranslation_hom, leftTranslation_hom,
      MonObj.comp_mul, _root_.mul_assoc]
  rw [rationalTranslate, rationalTranslate, rationalTranslate, h, Over.comp_left, ← Set.image_comp]
  rfl

theorem rationalTranslate_mul_apply (a b : Jpt) (Z : Set J.toScheme) :
    rationalTranslate J (a * b) Z = rationalTranslate J a (rationalTranslate J b Z) :=
  rationalTranslate_mul J a b Z

theorem rationalTranslate_one_apply (Z : Set J.toScheme) : rationalTranslate J 1 Z = Z :=
  rationalTranslate_one J Z

/-- The subgroup of rational sections whose translations preserve the closed
subset setwise. -/
def rationalTranslationStabilizer (Z : Set J.toScheme) : Subgroup Jpt where
  carrier := {a | rationalTranslate J a Z = Z}
  one_mem' := rationalTranslate_one J Z
  mul_mem' := by
    intro a b ha hb
    change rationalTranslate J a Z = Z at ha
    change rationalTranslate J b Z = Z at hb
    change rationalTranslate J (a * b) Z = Z
    rw [rationalTranslate_mul, hb, ha]
  inv_mem' := by
    intro a ha
    change rationalTranslate J a Z = Z at ha
    change rationalTranslate J a⁻¹ Z = Z
    calc
      rationalTranslate J a⁻¹ Z = rationalTranslate J a⁻¹ (rationalTranslate J a Z) :=
        congrArg (rationalTranslate J a⁻¹) ha.symm
      _ = rationalTranslate J (a⁻¹ * a) Z := (rationalTranslate_mul J _ _ _).symm
      _ = Z := by rw [inv_mul_cancel, rationalTranslate_one]

private def oneSidedTranslationCondition (Z : Set J.toScheme) : Set J.toScheme :=
  ⋂ z : {s : Jpt // evaluateSection s ∈ Z},
    (leftTranslation z.val).hom.left ⁻¹' Z

/-- A closed condition for a point and its inverse to translate each rational
point of (Z) back into (Z). -/
def translationStabilizerLocus (Z : Set J.toScheme) : Set J.toScheme :=
  oneSidedTranslationCondition J Z ∩ ι[G].left ⁻¹' oneSidedTranslationCondition J Z

private theorem isClosed_oneSidedTranslationCondition (Z : Set J.toScheme) (hZ : IsClosed Z) :
    IsClosed (oneSidedTranslationCondition J Z) :=
  isClosed_iInter fun z ↦ hZ.preimage (leftTranslation z.val).hom.left.continuous

theorem isClosed_translationStabilizerLocus (Z : Set J.toScheme) (hZ : IsClosed Z) :
    IsClosed (translationStabilizerLocus J Z) :=
  (isClosed_oneSidedTranslationCondition J Z hZ).inter
    ((isClosed_oneSidedTranslationCondition J Z hZ).preimage ι[G].left.continuous)

private theorem leftTranslation_eval_comm (a z : Jpt) :
    (leftTranslation z).hom.left (evaluateSection a) =
      (leftTranslation a).hom.left (evaluateSection z) := by
  rw [← evaluateSection_comp, ← evaluateSection_comp]
  simp [mul_comm]

private theorem eval_mem_oneSidedTranslationCondition_iff
    (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hd : closure (Z ∩ rationalPointSet G) = Z) (a : Jpt) :
    evaluateSection a ∈ oneSidedTranslationCondition J Z ↔ rationalTranslate J a Z ⊆ Z := by
  simp only [oneSidedTranslationCondition, Set.mem_iInter, Set.mem_preimage,
    leftTranslation_eval_comm J a]
  let t := (leftTranslation a).hom.left
  change (∀ z : {s : Jpt // evaluateSection s ∈ Z}, t (evaluateSection z.val) ∈ Z) ↔ t '' Z ⊆ Z
  constructor
  · intro h
    have hsub : Z ∩ rationalPointSet G ⊆ t ⁻¹' Z := by
      rintro _ ⟨hz, z, rfl⟩
      exact h ⟨z, hz⟩
    have hc := closure_minimal hsub (hZ.preimage t.continuous)
    rw [hd] at hc
    exact Set.image_subset_iff.mpr hc
  · intro h z
    exact h ⟨_, z.property, rfl⟩

/-- On rational sections the closed scheme-topological condition is precisely
the setwise translation stabilizer. -/
theorem eval_mem_translationStabilizerLocus_iff
    (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hd : closure (Z ∩ rationalPointSet G) = Z) (a : Jpt) :
    evaluateSection a ∈ translationStabilizerLocus J Z ↔ a ∈ rationalTranslationStabilizer J Z := by
  change (evaluateSection a ∈ oneSidedTranslationCondition J Z ∧
    evaluateSection a⁻¹ ∈ oneSidedTranslationCondition J Z) ↔ rationalTranslate J a Z = Z
  rw [eval_mem_oneSidedTranslationCondition_iff J Z hZ hd,
    eval_mem_oneSidedTranslationCondition_iff J Z hZ hd]
  constructor
  · rintro ⟨ha, hi⟩
    refine ha.antisymm ?_
    have h := Set.image_mono (f := (leftTranslation a).hom.left) hi
    change rationalTranslate J a (rationalTranslate J a⁻¹ Z) ⊆ rationalTranslate J a Z at h
    rwa [← rationalTranslate_mul, mul_inv_cancel, rationalTranslate_one] at h
  · intro ha
    refine ⟨ha.le, ?_⟩
    change a ∈ rationalTranslationStabilizer J Z at ha
    exact (rationalTranslationStabilizer J Z).inv_mem ha |>.le

set_option backward.isDefEq.respectTransparency false in
/-- Over an algebraically closed field the rational points are dense in each
closed subset of an abelian variety. -/
theorem closure_inter_rationalPointSet_eq_of_isAlgClosed [IsAlgClosed k]
    (Z : Set J.toScheme) (hZ : IsClosed Z) : closure (Z ∩ rationalPointSet G) = Z := by
  have : JacobsonSpace J.toScheme := LocallyOfFiniteType.jacobsonSpace J.toOver.hom
  have hClosed : closedPoints J.toScheme ⊆ rationalPointSet G := by
    intro x hx
    let s : 𝟙_ (Over B) ⟶ G := Over.homMk (pointOfClosedPoint J.toOver.hom x hx)
      (pointOfClosedPoint_comp _ _ _)
    exact ⟨s, pointOfClosedPoint_apply _ _ _ _⟩
  refine (closure_minimal Set.inter_subset_left hZ).antisymm ?_
  calc
    Z = closure (Z ∩ closedPoints J.toScheme) :=
      hZ.closure_eq.symm.trans
        (JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed).symm
    _ ⊆ closure (Z ∩ rationalPointSet G) :=
      closure_mono (Set.inter_subset_inter_right _ hClosed)

local notation "H[" Z "]" => rationalTranslationStabilizer J Z

/-- The reduced closed subgroup with these stabilizing rational sections. -/
abbrev translationStabilizerGroup (Z : Set J.toScheme) : Over B :=
  rationalSubgroupClosure J H[Z]

/-- The closed immersion of the translation stabilizer into the ambient variety. -/
abbrev translationStabilizerInclusion (Z : Set J.toScheme) : translationStabilizerGroup J Z ⟶ G :=
  rationalSubgroupClosureInclusion J H[Z]

theorem eval_mem_range_translationStabilizer_iff
    (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hd : closure (Z ∩ rationalPointSet G) = Z) (a : Jpt) :
    evaluateSection a ∈ Set.range (translationStabilizerInclusion J Z).left ↔ a ∈ H[Z] := by
  rw [range_rationalSubgroupClosureInclusion]
  constructor
  · intro ha
    apply (eval_mem_translationStabilizerLocus_iff J Z hZ hd a).mp
    apply closure_minimal _ (isClosed_translationStabilizerLocus J Z hZ) ha
    rintro _ ⟨b, hb, rfl⟩
    exact (eval_mem_translationStabilizerLocus_iff J Z hZ hd b).mpr hb
  · intro ha
    exact subset_closure ⟨a, ha, rfl⟩

/-- Over an algebraically closed field the reduced subgroup representing the
stabilizing translations has the full underlying closed stabilizer locus. -/
theorem range_translationStabilizer_eq_locus [IsAlgClosed k]
    (Z : Set J.toScheme) (hZ : IsClosed Z) :
    Set.range (translationStabilizerInclusion J Z).left = translationStabilizerLocus J Z := by
  have hd := closure_inter_rationalPointSet_eq_of_isAlgClosed J Z hZ
  let Y := translationStabilizerLocus J Z
  have hy : IsClosed Y := isClosed_translationStabilizerLocus J Z hZ
  rw [range_rationalSubgroupClosureInclusion]
  apply Set.Subset.antisymm
  · apply closure_minimal _ hy
    rintro _ ⟨a, ha, rfl⟩
    exact (eval_mem_translationStabilizerLocus_iff J Z hZ hd a).mpr ha
  · change Y ⊆ _
    rw [← closure_inter_rationalPointSet_eq_of_isAlgClosed J Y hy]
    apply closure_mono
    rintro _ ⟨ha, a, rfl⟩
    exact ⟨a, (eval_mem_translationStabilizerLocus_iff J Z hZ hd a).mp ha, rfl⟩

/-- The identity component of the reduced translation stabilizer over a perfect
field is an actual abelian variety. -/
theorem exists_abelian_identityComponent_translationStabilizer [PerfectField k]
    (Z : Set J.toScheme) :
    ∃ (H : GrpObj (translationStabilizerGroup J Z)) (A : AbelianVariety k)
      (i : A.toOver ⟶ translationStabilizerGroup J Z),
      IsMonHom (translationStabilizerInclusion J Z) ∧ IsMonHom i ∧ IsClosedImmersion i.left ∧
      Set.range i.left = connectedComponent (evaluateSection H.one) := by
  obtain ⟨hG, hi⟩ := exists_grpObj_rationalSubgroupClosure J H[Z]
  let P := translationStabilizerGroup J Z
  let hP : GrpObj P := hG
  have : IsProper P.hom := by
    change IsProper ((rationalSubgroupClosureIdeal J H[Z]).subschemeι ≫ J.toOver.hom)
    infer_instance
  have : IsReduced P.left := rationalSubgroupClosure_isReduced J H[Z]
  have : GeometricallyReduced P.hom := geometricallyReduced_of_perfectField P.hom
  have : GrpObj (Over.mk P.hom) := hG
  have : Smooth P.hom := smooth_of_grpObj P.hom
  have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  obtain ⟨A, j, hmon, hclosed, hr⟩ := exists_abelian_identity_component P
  exact ⟨hG, A, j, hi, hmon, hclosed, hr⟩


/-- An infinite geometric translation stabilizer gives a positive-dimensional
abelian subvariety whose every rational section preserves the closed subset. -/
theorem exists_positiveDimensional_abelianSubvariety_of_infinite_stabilizer [IsAlgClosed k]
    (Z : Set J.toScheme) (hZ : IsClosed Z) (hInf : (translationStabilizerLocus J Z).Infinite) :
    ∃ (A : AbelianVariety k) (i : A.toOver ⟶ G),
      IsMonHom i ∧ IsClosedImmersion i.left ∧ 0 < A.dim ∧
      ∀ a : 𝟙_ (Over B) ⟶ A.toOver, rationalTranslate J (a ≫ i) Z = Z := by
  let H := rationalTranslationStabilizer J Z
  obtain ⟨n, c, hc⟩ := exists_abelianCosets_rationalSubgroupClosure J H
  have hRange : (⋃ i, Set.range (c i).embedding.left) = translationStabilizerLocus J Z :=
    hc.trans ((range_rationalSubgroupClosureInclusion J H).symm.trans
      (range_translationStabilizer_eq_locus J Z hZ))
  have hpos : ∃ i : Fin n, 0 < (c i).A.dim := by
    by_contra! h
    apply hInf
    rw [← hRange]
    apply Set.finite_iUnion
    intro i
    have : Nonempty (TopologicalSpace.IrreducibleCloseds (c i).A.toScheme) :=
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
    have hzero : (c i).A.dim = 0 := (h i).antisymm Order.krullDim_nonneg
    have := (AbelianVariety.surjective_zeroSection_iff (c i).A).mpr hzero
    have : Finite (c i).A.toScheme := Finite.of_surjective _ (c i).A.zeroSection.surjective
    exact Set.finite_range _
  obtain ⟨j, hj⟩ := hpos
  let b := c j
  have hd := closure_inter_rationalPointSet_eq_of_isAlgClosed J Z hZ
  have hmem (a : 𝟙_ (Over B) ⟶ b.A.toOver) : b.origin * (a ≫ b.inclusion) ∈ H := by
    apply (eval_mem_translationStabilizerLocus_iff J Z hZ hd _).mp
    have ha : a ≫ b.embedding = b.origin * (a ≫ b.inclusion) := by
      rw [RationalAbelianCoset.embedding, ← Category.assoc, comp_leftTranslation_hom]
      simp
    rw [← ha, evaluateSection_comp, ← hRange]
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_range_self _⟩
  have hOrigin : b.origin ∈ H := by
    have hOne : η[b.A.toOver] ≫ b.inclusion = (1 : Jpt) := by
      simp [MonObj.one_eq_one]
    simpa only [hOne, _root_.mul_one] using hmem η[b.A.toOver]
  refine ⟨b.A, b.inclusion, b.isMonHom, b.isClosedImmersion, hj, fun a ↦ ?_⟩
  have ha := H.mul_mem (H.inv_mem hOrigin) (hmem a)
  rw [← _root_.mul_assoc, inv_mul_cancel, _root_.one_mul] at ha
  exact ha


private theorem rationalTranslate_eq_of_subset (Z : Set J.toScheme) (hZ : IsClosed Z)
    (a : Jpt) (ha : rationalTranslate J a Z ⊆ Z) :
    rationalTranslate J a Z = Z := by
  have : IsNoetherian J.toScheme := ⟨⟩
  have : TopologicalSpace.NoetherianSpace J.toScheme := inferInstance
  let e (n : ℕ) := (Over.forget B).mapIso (leftTranslation (a ^ n))
  let chain (n : ℕ) : TopologicalSpace.Closeds J.toScheme :=
    ⟨rationalTranslate J (a ^ n) Z, (e n).hom.homeomorph.isClosedMap _ hZ⟩
  have hwf : WellFoundedLT (TopologicalSpace.Closeds J.toScheme) := inferInstance
  obtain ⟨M, ⟨n, rfl⟩, hM⟩ := hwf.exists_minimal (Set.range chain) (Set.range_nonempty chain)
  have h₁ : chain (n + 1) ≤ chain n := by
    change rationalTranslate J (a ^ (n + 1)) Z ⊆ rationalTranslate J (a ^ n) Z
    rw [pow_succ, rationalTranslate_mul]
    exact Set.image_mono ha
  have h₂ : chain n ≤ chain (n + 1) := hM (Set.mem_range_self (n + 1)) h₁
  have he : rationalTranslate J (a ^ (n + 1)) Z = rationalTranslate J (a ^ n) Z :=
    congrArg (fun S : TopologicalSpace.Closeds J.toScheme ↦ (S : Set J.toScheme))
      (h₁.antisymm h₂)
  rw [pow_succ, rationalTranslate_mul] at he
  exact (Set.image_injective.mpr (e n).hom.homeomorph.injective) he

/-- A translation of a closed locus into itself preserves that locus. -/
theorem rationalTranslate_eq_of_subset_of_isClosed (Z : Set J.toScheme) (hZ : IsClosed Z)
    (a : Jpt) (ha : rationalTranslate J a Z ⊆ Z) : rationalTranslate J a Z = Z :=
  rationalTranslate_eq_of_subset J Z hZ a ha

/-- On a rationally dense closed subset of an abelian variety, a finite list
of rational points tests whether any rational translation stabilizes it.
The same list works for every translation. -/
theorem exists_finite_rational_translation_stabilizer_tests
    (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hd : closure (Z ∩ rationalPointSet G) = Z) :
    ∃ S : Finset {z : Jpt // evaluateSection z ∈ Z}, ∀ a : Jpt,
      (∀ z ∈ S, evaluateSection (a * z.val) ∈ Z) ↔ a ∈ H[Z] := by
  classical
  have : IsNoetherian J.toScheme := ⟨⟩
  have : TopologicalSpace.NoetherianSpace J.toScheme := inferInstance
  let I := {z : Jpt // evaluateSection z ∈ Z}
  let W := oneSidedTranslationCondition J Z
  let U (z : I) : Set J.toScheme := ((leftTranslation z.val).hom.left ⁻¹' Z)ᶜ
  have hopen (z : I) : IsOpen (U z) := (hZ.preimage (leftTranslation z.val).hom.left.continuous).isOpen_compl
  have hcover : Wᶜ ⊆ ⋃ z, U z := by
    intro x hx
    change x ∉ ⋂ z : I, (leftTranslation z.val).hom.left ⁻¹' Z at hx
    simp only [Set.mem_iInter, not_forall] at hx
    obtain ⟨z, hz⟩ := hx
    exact Set.mem_iUnion.mpr ⟨z, hz⟩
  obtain ⟨S, hS⟩ := (TopologicalSpace.NoetherianSpace.isCompact Wᶜ).elim_finite_subcover
    U hopen hcover
  refine ⟨S, fun a ↦ ?_⟩
  have translate_eval (z : Jpt) :
      (leftTranslation z).hom.left (evaluateSection a) = evaluateSection (a * z) := by
    rw [← evaluateSection_comp]
    simp [mul_comm]
  constructor
  · intro ha
    have hW : evaluateSection a ∈ W := by
      by_contra hn
      obtain ⟨z, hz, hne⟩ := Set.mem_iUnion₂.mp (hS hn)
      change (leftTranslation z.val).hom.left (evaluateSection a) ∉ Z at hne
      rw [translate_eval] at hne
      exact hne (ha z hz)
    exact rationalTranslate_eq_of_subset J Z hZ a
      ((eval_mem_oneSidedTranslationCondition_iff J Z hZ hd a).mp hW)
  · intro ha z _
    have hW := (eval_mem_translationStabilizerLocus_iff J Z hZ hd a).mpr ha
    have hz := Set.mem_iInter.mp hW.1 z
    change (leftTranslation z.val).hom.left (evaluateSection a) ∈ Z at hz
    rwa [translate_eval] at hz


/-- One can choose finitely many coordinates in a rationally dense closed subset
so that the rational fibre of the difference map through the resulting tuple
is precisely its group of stabilizing translations. -/
theorem exists_rational_differenceFibre_equiv_translationStabilizer
    (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hd : closure (Z ∩ rationalPointSet G) = Z)
    (x : Jpt) (hx : evaluateSection x ∈ Z) :
    ∃ S : Finset {z : Jpt // evaluateSection z ∈ Z},
      Nonempty ({p : Jpt × (↥S → Jpt) //
        evaluateSection p.1 ∈ Z ∧ (∀ z : ↥S, evaluateSection (p.2 z) ∈ Z) ∧
          ∀ z : ↥S, p.2 z / p.1 = z.val.val / x} ≃ H[Z]) := by
  obtain ⟨S, hS⟩ := exists_finite_rational_translation_stabilizer_tests J Z hZ hd
  let F := {p : Jpt × (↥S → Jpt) //
    evaluateSection p.1 ∈ Z ∧ (∀ z : ↥S, evaluateSection (p.2 z) ∈ Z) ∧
      ∀ z : ↥S, p.2 z / p.1 = z.val.val / x}
  have hcoord (p : F) (z : ↥S) : p.val.2 z = (p.val.1 / x) * z.val.val := by
    calc
      p.val.2 z = (p.val.2 z / p.val.1) * p.val.1 := (div_mul_cancel _ _).symm
      _ = (z.val.val / x) * p.val.1 := by rw [p.property.2.2 z]
      _ = (p.val.1 / x) * z.val.val := by
        simp only [div_eq_mul_inv]
        ac_rfl
  have htranslate (a : H[Z]) (z : Jpt) (hz : evaluateSection z ∈ Z) :
      evaluateSection (a.val * z) ∈ Z := by
    have ha : rationalTranslate J a.val Z = Z := a.property
    have hm : evaluateSection (a.val * z) ∈ rationalTranslate J a.val Z := by
      refine ⟨evaluateSection z, hz, ?_⟩
      rw [← evaluateSection_comp]
      simp
    rw [ha] at hm
    exact hm
  let toStab (p : F) : H[Z] := ⟨p.val.1 / x, (hS _).mp (fun z hz ↦ by
    rw [← hcoord p ⟨z, hz⟩]
    exact p.property.2.1 ⟨z, hz⟩)⟩
  let toFibre (a : H[Z]) : F := ⟨⟨a.val * x, fun z ↦ a.val * z.val.val⟩,
    htranslate a x hx, fun z ↦ htranslate a z.val.val z.val.property,
    fun z ↦ mul_div_mul_left_eq_div _ _ _⟩
  refine ⟨S, ⟨⟨toStab, toFibre, ?_, ?_⟩⟩⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · exact div_mul_cancel p.val.1 x
    · funext z
      exact (hcoord p z).symm
  · intro a
    apply Subtype.ext
    exact mul_div_cancel_right a.val x

end

end GonalityDensity

#print axioms GonalityDensity.eval_mem_translationStabilizerLocus_iff
#print axioms GonalityDensity.closure_inter_rationalPointSet_eq_of_isAlgClosed
#print axioms GonalityDensity.eval_mem_range_translationStabilizer_iff
#print axioms GonalityDensity.range_translationStabilizer_eq_locus
#print axioms GonalityDensity.exists_abelian_identityComponent_translationStabilizer

#print axioms GonalityDensity.exists_positiveDimensional_abelianSubvariety_of_infinite_stabilizer

#print axioms GonalityDensity.exists_finite_rational_translation_stabilizer_tests

#print axioms GonalityDensity.exists_rational_differenceFibre_equiv_translationStabilizer
