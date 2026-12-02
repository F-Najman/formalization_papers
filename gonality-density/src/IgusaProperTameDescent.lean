import IgusaProperStep
import IgusaAllTameDescent

/-! # Descent of rational functions on the smooth proper Igusa tower -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaMarkedTower IgusaGonality IgusaPrimitiveChart
open scoped IntermediateField

namespace IgusaProperTameDescent

noncomputable section

universe u

private theorem fieldMap_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    f.functionFieldMap = g.functionFieldMap := by subst g; rfl

section Comparison

variable {K : Type u} [Field K]
variable {A B S Y : Scheme.{u}} [IsIntegral A] [IsIntegral B] [IsIntegral S] [IsIntegral Y]
  [QuasiSeparatedSpace Y]
variable (f : A ⟶ S) [IsFinite f] [Surjective f]
  (g : B ⟶ S) [IsFinite g] [Surjective g] (j : S ⟶ Y) [IsOpenImmersion j]
variable (mA : A ⟶ Spec (.of K)) [LocallyOfFiniteType mA]
  (mB : B ⟶ Spec (.of K)) [LocallyOfFiniteType mB]

private abbrev norm (X : Scheme.{u}) [IsIntegral X] :=
  (genericInclusion X).normalization

private instance normIntegral (X : Scheme.{u}) [IsIntegral X] [QuasiSeparatedSpace X] :
    IsIntegral (norm X) := by
  let a := genericInclusion X
  have : IsNormalScheme a.normalization := isNormalScheme_normalization_of_field a
  have : QuasiCompact a.toNormalization := quasiCompact_of_noetherianSpace_source _
  have : IsDominant a.toNormalization := inferInstance
  have : IrreducibleSpace a.normalization := a.toNormalization.irreducibleSpace_of_isDominant
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, inferInstance⟩

private abbrev normalToAffine (X : Scheme.{u}) [IsIntegral X] [QuasiSeparatedSpace X] :
    norm X ⟶ X :=
  (genericInclusion X).fromNormalization

private def affineNormalizationFieldEquiv {X : Scheme.{u}} [IsIntegral X] [QuasiSeparatedSpace X]
    (m : X ⟶ Spec (.of K)) [LocallyOfFiniteType m] :
    X.functionField ≃+* (norm X).functionField := by
  let n := normalToAffine X
  have : IsFinite n := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType m
  have : IsModification n := inferInstanceAs (IsModification (genericInclusion X).fromNormalization)
  have : IsDominant n := inferInstance
  have : IsIso n.functionFieldMap := IsModification.isIso_functionFieldMap n
  exact n.functionFieldEquiv

private theorem affineNormalizationFieldEquiv_apply {X : Scheme.{u}} [IsIntegral X]
    [QuasiSeparatedSpace X] (m : X ⟶ Spec (.of K)) [LocallyOfFiniteType m] (a : X.functionField) :
    affineNormalizationFieldEquiv m a = (normalToAffine X).functionFieldMap.hom a :=
  rfl

private instance interiorDominant [QuasiSeparatedSpace A] :
    IsDominant (coverNormalizationInterior f j) :=
  isDominant_of_isOpenImmersion _

/-- The canonical identification from the proper normalization to the primitive affine field. -/
def coverToAffineField [QuasiSeparatedSpace A] :
    (coverNormalization f j).functionField ≃+* A.functionField :=
  (coverNormalizationInterior f j).functionFieldEquiv.trans
    (affineNormalizationFieldEquiv mA).symm

omit [IsIntegral S] [IsIntegral Y] [Surjective f] in
private theorem coverToAffineField_normalize [QuasiSeparatedSpace A]
    (z : (coverNormalization f j).functionField) :
    (normalToAffine A).functionFieldMap.hom (coverToAffineField f j mA z) =
      (coverNormalizationInterior f j).functionFieldMap.hom z :=
  (affineNormalizationFieldEquiv mA).apply_symm_apply _

set_option maxHeartbeats 600000 in
private theorem coverToAffineField_projection [QuasiSeparatedSpace A]
    (z : Y.functionField) :
    coverToAffineField f j mA ((coverNormalizationMap f j).functionFieldMap.hom z) =
      f.functionFieldMap.hom (j.functionFieldMap.hom z) := by
  let n := normalToAffine A
  let i := coverNormalizationInterior f j
  let q := coverNormalizationMap f j
  have hi : i ≫ q = n ≫ f ≫ j := by
    exact (coverNormalizationInterior_isPullback f j).w.trans (Category.assoc _ _ _)
  have h := (Scheme.Hom.functionFieldMap_comp i q).symm.trans
    ((fieldMap_congr hi).trans ((Scheme.Hom.functionFieldMap_comp n (f ≫ j)).trans
      (congrArg (· ≫ n.functionFieldMap) (Scheme.Hom.functionFieldMap_comp f j))))
  apply (affineNormalizationFieldEquiv mA).injective
  change n.functionFieldMap.hom (coverToAffineField f j mA (q.functionFieldMap.hom z)) = _
  rw [coverToAffineField_normalize]
  exact congrArg (fun a : Y.functionField ⟶ (norm A).functionField ↦ a.hom z) h

set_option maxHeartbeats 900000 in
omit [IsIntegral S] [IsIntegral Y] [Surjective f] [Surjective g] in
private theorem coverToAffineField_step [QuasiSeparatedSpace A] [QuasiSeparatedSpace B]
    (t : A ⟶ B) [IsFinite t] [IsDominant t] (ht : t ≫ g = f)
    (z : (coverNormalization g j).functionField) :
    let _ := coverNormalizationMapOf_dominant f g j t ht
    coverToAffineField f j mA ((coverNormalizationMapOf f g j t ht).functionFieldMap.hom z) =
      t.functionFieldMap.hom (coverToAffineField g j mB z) := by
  dsimp only
  let nA := normalToAffine A
  let nB := normalToAffine B
  let iA := coverNormalizationInterior f j
  let iB := coverNormalizationInterior g j
  let a := affineNormalizationStep t
  let s := coverNormalizationMapOf f g j t ht
  have : IsDominant a := affineNormalizationStep_dominant t
  have : IsDominant s := coverNormalizationMapOf_dominant f g j t ht
  have hAff : nB.functionFieldMap ≫ a.functionFieldMap =
      t.functionFieldMap ≫ nA.functionFieldMap :=
    (Scheme.Hom.functionFieldMap_comp a nB).symm.trans
      ((fieldMap_congr (affineNormalizationStep_comp t)).trans
        (Scheme.Hom.functionFieldMap_comp nA t))
  have hPr : s.functionFieldMap ≫ iA.functionFieldMap =
      iB.functionFieldMap ≫ a.functionFieldMap :=
    (Scheme.Hom.functionFieldMap_comp iA s).symm.trans
      ((fieldMap_congr (coverNormalizationInterior_natural f g j t ht)).trans
        (Scheme.Hom.functionFieldMap_comp a iB))
  apply (affineNormalizationFieldEquiv mA).injective
  change nA.functionFieldMap.hom (coverToAffineField f j mA (s.functionFieldMap.hom z)) =
    nA.functionFieldMap.hom (t.functionFieldMap.hom (coverToAffineField g j mB z))
  rw [coverToAffineField_normalize]
  calc
    _ = a.functionFieldMap.hom (iB.functionFieldMap.hom z) :=
      congrArg (fun k : (coverNormalization g j).functionField ⟶ (norm A).functionField ↦
        k.hom z) hPr
    _ = a.functionFieldMap.hom (nB.functionFieldMap.hom (coverToAffineField g j mB z)) :=
      congrArg a.functionFieldMap.hom (coverToAffineField_normalize g j mB z).symm
    _ = _ := congrArg (fun k : B.functionField ⟶ (norm A).functionField ↦
      k.hom (coverToAffineField g j mB z)) hAff

end Comparison

section Marked

variable {K : Type u} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]
  (T : Mark K p N)

abbrev tameCompactification := componentCompactification K N T.tame T.fine T.point

/-- The actual smooth proper tame component. -/
abbrev properBase := (tameCompactification T).Xbar

/-- The actual proper normalization at positive level p^(n+1). -/
abbrev properCover (n : ℕ) :=
  properPrimitiveCover K N T.tame T.fine p T.model.equation T.model.supersingular T.marking n

/-- The structure map from the proper positive level to the proper tame component. -/
abbrev properProjection (n : ℕ) : properCover T n ⟶ properBase T :=
  properPrimitiveCoverMap K N T.tame T.fine p T.model.equation T.model.supersingular T.marking n

/-- The proper transition induced by the affine forgetful map. -/
abbrev properStep (n : ℕ) : properCover T (n + 1) ⟶ properCover T n := by
  let r := properPrimitiveForget K N T.tame T.fine p T.model.equation T.model.supersingular
    T.marking n
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `r)

instance properCover_integral (n : ℕ) : IsIntegral (properCover T n) :=
  properPrimitiveCover_integral K N T.tame T.fine p T.model.equation T.model.supersingular
    T.marking n

instance properProjection_dominant (n : ℕ) : IsDominant (properProjection T n) :=
  properPrimitiveCover_dominant K N T.tame T.fine p T.model.equation T.model.supersingular
    T.marking n

instance properStep_dominant (n : ℕ) : IsDominant (properStep T n) := by
  have H := properPrimitiveForget_dominant K N T.tame T.fine p T.model.equation
    T.model.supersingular T.marking n
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)

instance properBase_over : (properBase T).Over (Spec (.of K)) := ⟨(tameCompactification T).p⟩

instance properCover_over (n : ℕ) : (properCover T n).Over (Spec (.of K)) :=
  ⟨properProjection T n ≫ (tameCompactification T).p⟩

instance properProjection_over (n : ℕ) : (properProjection T n).IsOver (Spec (.of K)) :=
  ⟨rfl⟩

private instance tameInclusion_over : (tameCompactification T).j.IsOver (Spec (.of K)) :=
  ⟨(tameCompactification T).obj.ι_π⟩

private instance tameInclusion_dominant : IsDominant (tameCompactification T).j :=
  componentCompactification_dominant K N T.tame T.fine T.point

private instance tame_proper_qs : QuasiSeparatedSpace (properBase T) := by
  let : IsNoetherian (properBase T) := isNoetherian_of_finiteType (tameCompactification T).p
  infer_instance

private instance affineProjection_finite (n : ℕ) : IsFinite (T.projection n) :=
  (componentPrimitive_finite_flat K N T.tame T.fine T.point p n).1

private instance affineProjection_surjective (n : ℕ) : Surjective (T.projection n) :=
  IgusaPrimitiveDivisor.surjective _ _ _ _

private instance affineStep_finite (n : ℕ) : IsFinite (T.forget n) := by
  have H := (primitiveForget_finite_flat_degree (componentFamily K N T.tame T.fine T.point).curve
    p (componentChar K N T.tame T.fine T.point p) n).1
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)

private instance affineCover_LocallyOfFiniteType (n : ℕ) :
    LocallyOfFiniteType (T.positive n ↘ Spec (.of K)) := by
  have : LocallyOfFiniteType T.baseMap :=
    (component_finiteType_quasiSeparated K N T.tame T.fine T.point).1
  exact inferInstanceAs (LocallyOfFiniteType (T.projection n ≫ T.baseMap))

private abbrev affineStructure (n : ℕ) := (T.positive n ↘ Spec (.of K))

/-- The canonical identification from the smooth proper normalization to the primitive affine
function field preserves the ground field. -/
def properToAffine (n : ℕ) : (properCover T n).functionField ≃ₐ[K] (T.positive n).functionField := by
  let e := coverToAffineField (T.projection n) (tameCompactification T).j (affineStructure T n)
  refine { __ := e, commutes' := fun c ↦ ?_ }
  have h := coverToAffineField_projection (T.projection n) (tameCompactification T).j
    (affineStructure T n) (algebraMap K (properBase T).functionField c)
  change e ((properProjection T n).functionFieldMap.hom
    (algebraMap K (properBase T).functionField c)) =
    (T.projection n).functionFieldMap.hom ((tameCompactification T).j.functionFieldMap.hom
      (algebraMap K (properBase T).functionField c)) at h
  rw [(properProjection T n).functionFieldMap_algebraMap K,
    (tameCompactification T).j.functionFieldMap_algebraMap K,
    (T.projection n).functionFieldMap_algebraMap K] at h
  exact h

/-- Proper and affine pullbacks from the tame level agree on every rational function. -/
theorem properToAffine_projection (n : ℕ) (z : (properBase T).functionField) :
    properToAffine T n ((properProjection T n).functionFieldMap.hom z) =
      (T.projection n).functionFieldMap.hom ((tameCompactification T).j.functionFieldMap.hom z) :=
  coverToAffineField_projection (T.projection n) (tameCompactification T).j (affineStructure T n) z

set_option maxHeartbeats 1300000 in
/-- Proper and affine pullbacks from the preceding positive level agree on every rational function. -/
theorem properToAffine_step (n : ℕ) (z : (properCover T n).functionField) :
    properToAffine T (n + 1) ((properStep T n).functionFieldMap.hom z) =
      (T.forget n).functionFieldMap.hom (properToAffine T n z) := by
  have H := coverToAffineField_step (T.projection (n + 1)) (T.projection n)
    (tameCompactification T).j (affineStructure T (n + 1)) (affineStructure T n)
    (T.forget n) (T.forget_projection n) z
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)

/-- The identification preserves the degree of the rational function over the ground field. -/
theorem properToAffine_degree (n : ℕ) (z : (properCover T n).functionField) :
    Module.finrank K⟮properToAffine T n z⟯ (T.positive n).functionField =
      Module.finrank K⟮z⟯ (properCover T n).functionField :=
  (properToAffine T n).finrank_adjoin_apply z

/-- Being pulled back from the proper tame curve is equivalent to affine descent. -/
theorem properToAffine_mem_range_projection (n : ℕ) (z : (properCover T n).functionField) :
    z ∈ Set.range (properProjection T n).functionFieldMap.hom ↔
      properToAffine T n z ∈ Set.range (T.projection n).functionFieldMap.hom := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(tameCompactification T).j.functionFieldMap.hom y,
      (properToAffine_projection T n y).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (tameCompactification T).j.functionFieldEquiv.surjective y
    refine ⟨x, (properToAffine T n).injective ?_⟩
    rw [properToAffine_projection T n x]
    exact (congrArg (T.projection n).functionFieldMap.hom hx).trans hy

/-- Being pulled back from the preceding proper positive level is equivalent to affine descent. -/
theorem properToAffine_mem_range_step (n : ℕ) (z : (properCover T (n + 1)).functionField) :
    z ∈ Set.range (properStep T n).functionFieldMap.hom ↔
      properToAffine T (n + 1) z ∈ Set.range (T.forget n).functionFieldMap.hom := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨properToAffine T n y, (properToAffine_step T n y).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (properToAffine T n).surjective y
    exact ⟨x, (properToAffine T (n + 1)).injective
      ((properToAffine_step T n x).trans hy)⟩

/-- The subfield pulled back from the immediately preceding proper curve. -/
def previousPullbacks : (n : ℕ) → Set (properCover T n).functionField
  | 0 => Set.range (properProjection T 0).functionFieldMap.hom
  | n + 1 => Set.range (properStep T n).functionFieldMap.hom

/-- The affine bounds at the first and higher steps give the same bounds on actual rational
functions on the proper normalizations. -/
theorem lemma_7_3_of_affine
    (hfirst : ∀ z : (T.positive 0).functionField,
      z ∉ Set.range (T.projection 0).functionFieldMap.hom →
      (p - 1) * principalIndex N ≤ 24 * Module.finrank K⟮z⟯ (T.positive 0).functionField)
    (hstep : ∀ (n : ℕ) (z : (T.positive (n + 1)).functionField),
      z ∉ Set.range (T.forget n).functionFieldMap.hom →
      (p - 1) * principalIndex N * p^(2 * (n + 1)) ≤
        24 * Module.finrank K⟮z⟯ (T.positive (n + 1)).functionField)
    (n : ℕ) (z : (properCover T n).functionField) (hz : z ∉ previousPullbacks T n) :
    (p - 1) * principalIndex N * p^(2 * n) ≤
      24 * Module.finrank K⟮z⟯ (properCover T n).functionField := by
  rw [← properToAffine_degree T n z]
  cases n with
  | zero =>
    simpa only [Nat.mul_zero, pow_zero, Nat.mul_one] using
      hfirst (properToAffine T 0 z) (fun h ↦ hz ((properToAffine_mem_range_projection T 0 z).mpr h))
  | succ n =>
    exact hstep n (properToAffine T (n + 1) z)
      (fun h ↦ hz ((properToAffine_mem_range_step T n z).mpr h))

/-- The affine low-degree descent criterion holds for the actual proper projection. -/
theorem corollary_7_4_of_affine (n : ℕ)
    (hAffine : ∀ z : (T.positive n).functionField,
      24 * Module.finrank K⟮z⟯ (T.positive n).functionField <
        (p^(n + 1)).totient * principalIndex N →
      z ∈ Set.range (T.projection n).functionFieldMap.hom)
    (z : (properCover T n).functionField)
    (hdeg : 24 * Module.finrank K⟮z⟯ (properCover T n).functionField <
      (p^(n + 1)).totient * principalIndex N) :
    z ∈ Set.range (properProjection T n).functionFieldMap.hom :=
  (properToAffine_mem_range_projection T n z).mpr
    (hAffine (properToAffine T n z) (by rwa [properToAffine_degree T n z]))

#print axioms properToAffine_projection
#print axioms properToAffine_step
#print axioms properToAffine_degree
#print axioms lemma_7_3_of_affine
#print axioms corollary_7_4_of_affine

end Marked

section AllTame

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]
  (T : Mark K p N)

/-- **Lemma 7.3** for literal rational functions on the smooth proper Igusa tower.
At n=0 the preceding curve is the proper tame base. At n>0 it is the preceding
proper normalization in the tower. -/
theorem lemma_7_3 (n : ℕ) (z : (properCover T n).functionField)
    (hz : z ∉ previousPullbacks T n) :
    (p - 1) * principalIndex N * p^(2 * n) ≤
      24 * Module.finrank K⟮z⟯ (properCover T n).functionField := by
  apply lemma_7_3_of_affine T _ _ n z hz
  · intro w hw
    simpa only [Nat.mul_zero, pow_zero, Nat.mul_one] using IgusaAllTame.lemma_7_3 T 0 w hw
  · intro m w hw
    exact IgusaAllTame.lemma_7_3 T (m + 1) w hw

/-- **Corollary 7.4** for literal rational functions on the smooth proper Igusa tower.
The function descends along the actual morphism to the proper tame component. -/
theorem corollary_7_4 (n : ℕ) (z : (properCover T n).functionField)
    (hdeg : 24 * Module.finrank K⟮z⟯ (properCover T n).functionField <
      (p^(n + 1)).totient * principalIndex N) :
    z ∈ Set.range (properProjection T n).functionFieldMap.hom :=
  corollary_7_4_of_affine T n (IgusaAllTame.corollary_7_4 T n) z hdeg

#print axioms lemma_7_3
#print axioms corollary_7_4

end AllTame

end

end IgusaProperTameDescent
