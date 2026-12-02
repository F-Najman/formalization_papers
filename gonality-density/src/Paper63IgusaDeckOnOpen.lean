import Paper63IgusaDeckCompatibility
import Paper63Standalone71Ordinary

/-! # The named proper Igusa deck action on open moduli charts -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass IgusaProperTameDescent
open IgusaFunctionFieldQuotient IgusaChartAction IgusaOrdinaryScheme IgusaPrimitiveDivisor

namespace Paper63
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

universe u

private theorem functionFieldMap_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {a b : X ⟶ Y} [IsDominant a] [IsDominant b] (h : a = b) :
    a.functionFieldMap = b.functionFieldMap := by
  subst b
  rfl

private theorem eq_of_functionFieldMap_eq_over {X Y S : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (q : Y ⟶ S) [IsSeparated q] {a b : X ⟶ Y}
    [IsDominant a] [IsDominant b] (hq : a ≫ q = b ≫ q)
    (h : a.functionFieldMap = b.functionFieldMap) : a = b := by
  apply ext_of_isDominant_of_isSeparated q hq (genericInclusion X)
  rw [← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
    ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, h]

variable {K : Type u} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
  [Fact p.Prime] [CharP K p] (T : Mark K p N)

local notation "X[" n "]" => T.positive n
local notation "Z[" n "]" => properCover T n
local notation "q[" n "]" => properProjection T n
local notation "f[" n "]" => T.projection n
local notation "j" => (tameCompactification T).j
local notation "r" => (tameCompactification T).p
local notation "E" => (componentFamily K N T.tame T.fine T.point).curve
local notation "h" => componentChar K N T.tame T.fine T.point p
local notation "ν[" n "]" => (genericInclusion X[n]).fromNormalization

private instance affineFinite (n : ℕ) : IsFinite f[n] :=
  (componentPrimitive_finite_flat K N T.tame T.fine T.point p n).1

private instance affineFiniteTypeOver (n : ℕ) :
    LocallyOfFiniteType (X[n] ↘ Spec (.of K)) := by
  have : LocallyOfFiniteType T.baseMap :=
    (component_finiteType_quasiSeparated K N T.tame T.fine T.point).1
  exact inferInstanceAs (LocallyOfFiniteType (f[n] ≫ T.baseMap))

private instance tameQuasiSeparated : QuasiSeparatedSpace (properBase T) := by
  have : IsNoetherian (properBase T) := isNoetherian_of_finiteType r
  infer_instance

private instance normalizedAffineIntegral (n : ℕ) :
    IsIntegral (genericInclusion X[n]).normalization := by
  let a := genericInclusion X[n]
  have : IsNormalScheme a.normalization := isNormalScheme_normalization_of_field a
  have : IsDominant a.toNormalization := inferInstance
  have : IrreducibleSpace a.normalization := a.toNormalization.irreducibleSpace_of_isDominant
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, inferInstance⟩

/-- The canonical open immersion from the normalized affine primitive chart into
the proper positive-level Igusa curve. -/
def properIgusaAffineOpen (n : ℕ) :
    (genericInclusion X[n]).normalization ⟶ Z[n] :=
  coverNormalizationInterior f[n] ((tameCompactification T).j)

instance properIgusaAffineOpen_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (properIgusaAffineOpen T n) :=
  coverNormalizationInterior_open f[n] ((tameCompactification T).j)

instance properIgusaAffineOpen_isDominant (n : ℕ) : IsDominant (properIgusaAffineOpen T n) :=
  isDominant_of_isOpenImmersion _

private instance normalization_dominant (n : ℕ) : IsDominant ν[n] := inferInstance

private theorem properIgusaAffineOpen_field (n : ℕ) (z : (Z[n]).functionField) :
    (properIgusaAffineOpen T n).functionFieldMap.hom z =
      (ν[n]).functionFieldMap.hom (properToAffine T n z) := by
  change _ = (ν[n]).functionFieldMap.hom
    (coverToAffineField f[n] ((tameCompactification T).j) (X[n] ↘ Spec (.of K)) z)
  have : IsFinite ν[n] :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (X[n] ↘ Spec (.of K))
  have : IsIso (ν[n]).functionFieldMap := IsModification.isIso_functionFieldMap _
  let e := (ν[n]).functionFieldEquiv
  have H := e.apply_symm_apply ((properIgusaAffineOpen T n).functionFieldMap.hom z)
  rw [coverToAffineField, RingEquiv.trans_apply]
  exact H.symm

private theorem overAut_isIso {X Y : Scheme.{u}} {f : X ⟶ Y}
    (a : Aut (Over.mk f)) : IsIso a.asIso.hom.left := by
  exact (Functor.mapIso (Over.forget Y) a.asIso).isIso_hom

/-- The proper multiplication-by-unit automorphism restricts to the normalization of the
actual affine primitive-divisor automorphism. This is an equality of scheme morphisms. -/
theorem properIgusaDeck_onAffineOpen (n : ℕ) (a : (ZMod (p ^ (n + 1)))ˣ) :
    let b : X[n] ⟶ X[n] := (affineIgusaDeck T n a).asIso.hom.left
    let _ := overAut_isIso (affineIgusaDeck T n a)
    properIgusaAffineOpen T n ≫ (properIgusaDeck T n a).asIso.hom.left =
      affineNormalizationStep b ≫ properIgusaAffineOpen T n := by
  dsimp only
  let A : Z[n] ⟶ Z[n] := (properIgusaDeck T n a).asIso.hom.left
  let b : X[n] ⟶ X[n] := (affineIgusaDeck T n a).asIso.hom.left
  let i := properIgusaAffineOpen T n
  let v := ν[n]
  have : IsIso A := overAut_isIso (properIgusaDeck T n a)
  have : IsIso b := overAut_isIso (affineIgusaDeck T n a)
  let c := affineNormalizationStep b
  have : IsDominant c := affineNormalizationStep_dominant b
  have : IsFinite q[n] := (lemma71_absolute_degree T n).1
  have hi : i ≫ q[n] = v ≫ f[n] ≫ j :=
    (coverNormalizationInterior_isPullback f[n] ((tameCompactification T).j)).w.trans
      (Category.assoc _ _ _)
  have hc : c ≫ v = v ≫ b := affineNormalizationStep_comp b
  have hA : A ≫ q[n] = q[n] := Over.w (properIgusaDeck T n a).asIso.hom
  have hb : b ≫ f[n] = f[n] := Over.w (affineIgusaDeck T n a).asIso.hom
  have hvc : c ≫ v ≫ f[n] ≫ j = v ≫ f[n] ≫ j := by
    rw [← Category.assoc c v, hc, Category.assoc v b, ← Category.assoc b (f[n]), hb]
  have hBase : (i ≫ A) ≫ q[n] = (c ≫ i) ≫ q[n] := by
    calc
      (i ≫ A) ≫ q[n] = i ≫ q[n] := by rw [Category.assoc, hA]
      _ = v ≫ f[n] ≫ j := hi
      _ = c ≫ (v ≫ f[n] ≫ j) := hvc.symm
      _ = (c ≫ i) ≫ q[n] := (congrArg (c ≫ ·) hi.symm).trans (Category.assoc c i (q[n])).symm
  have hField (z : (Z[n]).functionField) :
      properToAffine T n (A.functionFieldMap.hom z) =
        b.functionFieldMap.hom (properToAffine T n z) := by
    have H := properIgusaDeck_onField T n a⁻¹ z
    rw [show properIgusaDeck T n a⁻¹ = (properIgusaDeck T n a)⁻¹ from map_inv _ _,
      show affineIgusaDeck T n a⁻¹ = (affineIgusaDeck T n a)⁻¹ from map_inv _ _] at H
    exact H
  have hcField : v.functionFieldMap ≫ c.functionFieldMap =
      b.functionFieldMap ≫ v.functionFieldMap := by
    have hcomp := functionFieldMap_congr hc
    exact (Scheme.Hom.functionFieldMap_comp c v).symm.trans
      (hcomp.trans (Scheme.Hom.functionFieldMap_comp v b))
  apply eq_of_functionFieldMap_eq_over q[n] hBase
  apply CommRingCat.hom_ext
  ext z
  rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp,
    CommRingCat.comp_apply, CommRingCat.comp_apply, properIgusaAffineOpen_field T n,
    properIgusaAffineOpen_field T n, hField]
  exact congrArg (fun (t : (X[n]).functionField ⟶ (genericInclusion X[n]).normalization.functionField) ↦
    t.hom (properToAffine T n z)) hcField.symm

private abbrev generatorInclusion (n : ℕ) :
    generators E p h n ⟶ X[n] :=
  (generatorToResidual E p h n).left

private instance generatorInclusion_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (generatorInclusion T n) :=
  inferInstanceAs (IsOpenImmersion (fromGeneratorOpen E p h n))

/-- The pullback of the generator moduli chart to the normalized affine cover. -/
abbrev normalizedIgusaGeneratorOpen (n : ℕ) : Scheme.{u} :=
  pullback ν[n] (generatorInclusion T n)

/-- The canonical immersion of the normalized generator chart into the proper curve. -/
abbrev properIgusaGeneratorOpen (n : ℕ) : normalizedIgusaGeneratorOpen T n ⟶ Z[n] :=
  pullback.fst ν[n] (generatorInclusion T n) ≫ properIgusaAffineOpen T n

instance properIgusaGeneratorOpen_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (properIgusaGeneratorOpen T n) := by
  have : IsOpenImmersion (pullback.fst ν[n] (generatorInclusion T n)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  infer_instance

/-- The map from the normalized generator chart to the original generator moduli scheme. -/
abbrev normalizedIgusaGeneratorProjection (n : ℕ) :
    normalizedIgusaGeneratorOpen T n ⟶ generators E p h n :=
  pullback.snd ν[n] (generatorInclusion T n)

/-- The actual multiplication morphism on the normalized generator chart. -/
def normalizedIgusaGeneratorDeck (n : ℕ) (a : (ZMod (p ^ (n + 1)))ˣ) :
    normalizedIgusaGeneratorOpen T n ⟶ normalizedIgusaGeneratorOpen T n := by
  let b : X[n] ⟶ X[n] := (affineIgusaDeck T n a).asIso.hom.left
  have : IsIso b := overAut_isIso (affineIgusaDeck T n a)
  refine pullback.lift (pullback.fst ν[n] (generatorInclusion T n) ≫ affineNormalizationStep b)
    (normalizedIgusaGeneratorProjection T n ≫ (generatorUnit E p h n a).left) ?_
  have H := affineIgusaDeck_onGenerators T n a
  change generatorInclusion T n ≫ b =
    (generatorUnit E p h n a).left ≫ generatorInclusion T n at H
  rw [Category.assoc, affineNormalizationStep_comp, pullback.condition_assoc,
    H, Category.assoc]

/-- On the original generator chart the induced scheme morphism is multiplication
by the specified unit. -/
theorem normalizedIgusaGeneratorDeck_projection (n : ℕ) (a : (ZMod (p ^ (n + 1)))ˣ) :
    normalizedIgusaGeneratorDeck T n a ≫ normalizedIgusaGeneratorProjection T n =
      normalizedIgusaGeneratorProjection T n ≫ (generatorUnit E p h n a).left :=
  pullback.lift_snd _ _ _

/-- The named proper action commutes with the canonical immersion of the generator chart. -/
theorem properIgusaDeck_onGeneratorOpen (n : ℕ) (a : (ZMod (p ^ (n + 1)))ˣ) :
    properIgusaGeneratorOpen T n ≫ (properIgusaDeck T n a).asIso.hom.left =
      normalizedIgusaGeneratorDeck T n a ≫ properIgusaGeneratorOpen T n := by
  let b : X[n] ⟶ X[n] := (affineIgusaDeck T n a).asIso.hom.left
  have : IsIso b := overAut_isIso (affineIgusaDeck T n a)
  let c := affineNormalizationStep b
  let i := properIgusaAffineOpen T n
  let s := pullback.fst ν[n] (generatorInclusion T n)
  have hc : normalizedIgusaGeneratorDeck T n a ≫ s = s ≫ c := pullback.lift_fst _ _ _
  have hi : i ≫ (properIgusaDeck T n a).asIso.hom.left = c ≫ i :=
    properIgusaDeck_onAffineOpen T n a
  change (s ≫ i) ≫ _ = normalizedIgusaGeneratorDeck T n a ≫ (s ≫ i)
  rw [Category.assoc s i, hi, ← Category.assoc s c i, ← hc, Category.assoc]

/-- The scheme morphism underlying the named congruence action. -/
abbrev properIgusaStepDeckHom (n : ℕ) (a : IgusaOrdinaryCongruence.transitionKernel p n) :
    Z[n + 1] ⟶ Z[n + 1] :=
  (properIgusaStepDeck T n a).asIso.hom.left

private abbrev properIgusaDeckHom (n : ℕ) (a : (ZMod (p ^ (n + 1)))ˣ) :
    Z[n] ⟶ Z[n] :=
  (properIgusaDeck T n a).asIso.hom.left

/-- The order-p step deck transformations are the actual upper-level unit
automorphisms when viewed as morphisms of the proper scheme. -/
theorem properIgusaStepDeck_underlying_eq (n : ℕ)
    (a : IgusaOrdinaryCongruence.transitionKernel p n) :
    properIgusaStepDeckHom T n a = properIgusaDeckHom T (n + 1) a.val := by
  let A := properIgusaStepDeckHom T n a
  let C := properIgusaDeckHom T (n + 1) a.val
  let s := properStep T n
  have : IsIso A := overAut_isIso (properIgusaStepDeck T n a)
  have : IsIso C := overAut_isIso (properIgusaDeck T (n + 1) a.val)
  have : IsFinite q[n + 1] := (lemma71_absolute_degree T (n + 1)).1
  have ha : A ≫ s = s := Over.w (properIgusaStepDeck T n a).asIso.hom
  have hc : C ≫ q[n + 1] = q[n + 1] := Over.w (properIgusaDeck T (n + 1) a.val).asIso.hom
  have hs : s ≫ q[n] = q[n + 1] := by
    have H := properPrimitiveForget_comp K N T.tame T.fine p T.model.equation
      T.model.supersingular T.marking n
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)
  have hBase : A ≫ q[n + 1] = C ≫ q[n + 1] := by
    calc
      A ≫ q[n + 1] = A ≫ (s ≫ q[n]) := congrArg (A ≫ ·) hs.symm
      _ = (A ≫ s) ≫ q[n] := (Category.assoc A s (q[n])).symm
      _ = s ≫ q[n] := congrArg (· ≫ q[n]) ha
      _ = C ≫ q[n + 1] := hs.trans hc.symm
  apply eq_of_functionFieldMap_eq_over q[n + 1] hBase
  apply CommRingCat.hom_ext
  ext z
  have H := properIgusaStepDeck_restricts T n a⁻¹ z
  rw [show properIgusaStepDeck T n a⁻¹ = (properIgusaStepDeck T n a)⁻¹ from map_inv _ _,
    show (a⁻¹).val = (a.val)⁻¹ from rfl,
    show properIgusaDeck T (n + 1) (a.val)⁻¹ =
      (properIgusaDeck T (n + 1) a.val)⁻¹ from map_inv _ _] at H
  exact H

/-- The order-p step action commutes with the normalized affine inclusion at the
upper level via the actual congruence subgroup of the upper affine unit group. -/
theorem properIgusaStepDeck_onAffineOpen (n : ℕ)
    (a : IgusaOrdinaryCongruence.transitionKernel p n) :
    let b : X[n + 1] ⟶ X[n + 1] := (affineIgusaDeck T (n + 1) a.val).asIso.hom.left
    let _ := overAut_isIso (affineIgusaDeck T (n + 1) a.val)
    properIgusaAffineOpen T (n + 1) ≫ properIgusaStepDeckHom T n a =
      affineNormalizationStep b ≫ properIgusaAffineOpen T (n + 1) := by
  dsimp only
  rw [properIgusaStepDeck_underlying_eq T n a]
  exact properIgusaDeck_onAffineOpen T (n + 1) a.val

/-- On the upper ordinary generator chart the step deck action is multiplication
by the corresponding congruence unit. -/
theorem properIgusaStepDeck_onGeneratorOpen (n : ℕ)
    (a : IgusaOrdinaryCongruence.transitionKernel p n) :
    properIgusaGeneratorOpen T (n + 1) ≫ properIgusaStepDeckHom T n a =
      normalizedIgusaGeneratorDeck T (n + 1) a.val ≫ properIgusaGeneratorOpen T (n + 1) := by
  rw [properIgusaStepDeck_underlying_eq T n a]
  exact properIgusaDeck_onGeneratorOpen T (n + 1) a.val

private theorem isIso_pullbackSnd_morphismRestrict {A B C : Scheme.{u}}
    (v : A ⟶ C) (g : B ⟶ C) {U : C.Opens} (hU : IsIso (v ∣_ U)) :
    IsIso (pullback.snd v g ∣_ (g ⁻¹ᵁ U)) := by
  have H := (isPullback_morphismRestrict (pullback.snd v g) (g ⁻¹ᵁ U)).flip.paste_horiz
    (IsPullback.of_hasPullback v g)
  rw [← morphismRestrict_ι] at H
  exact (H.of_right' (isPullback_morphismRestrict v U).flip).isIso_snd_of_isIso

open Opposite ModuliProblem IsLocalRing IgusaAuxiliaryModuli

section Ordinary
variable {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (M : Mark k p N)
private abbrev fieldEllObj (V : EllipticCurveGeom (Spec (.of k))) : EllObj (Spec (.of k)) :=
  EllObj.mk (Spec (.of k)) (𝟙 _) V
private abbrev fieldMarkAt (V : EllipticCurveGeom (Spec (.of k))) (N : ℕ) [NeZero N] :=
  (gamma (Spec (.of k)) N).obj (op (fieldEllObj V))

/-- At every generator over an ordinary geometric marking, the normalized chart
identifies locally with the original generator moduli scheme. -/
theorem normalizedIgusaGeneratorProjection_isIso_near_ordinary (n : ℕ)
    {V : EllipticCurveGeom (Spec (.of k))} (hOrd : IsGeometricallyOrdinary V p)
    (α : fieldMarkAt V N)
    (hα : classifyFullLevel (X := fieldEllObj V) α (closedPoint k) ∈ connectedComponent M.point)
    (x : generators (componentFamily k N M.tame M.fine M.point).curve p
      (componentChar k N M.tame M.fine M.point p) n)
    (hx : M.projection n (generatorInclusion M n x) = componentSection M α hα (closedPoint k)) :
    ∃ U, x ∈ U ∧ IsIso (normalizedIgusaGeneratorProjection M n ∣_ U) := by
  let f := M.projection n
  let v := (genericInclusion (M.positive n)).fromNormalization
  let g := generatorInclusion M n
  let z := g x
  have : SmoothOfRelativeDimension 1 M.baseMap := component_smooth k N M.tame M.fine M.point
  have : Smooth M.baseMap := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨U, hzU, hU⟩ := lemma71_etale_at_ordinary_affine M n hOrd α hα z hx
  have : Smooth (U.ι ≫ (f ≫ M.baseMap)) := by
    rw [← Category.assoc]
    exact inferInstanceAs (Smooth ((U.ι ≫ f) ≫ M.baseMap))
  let t : U.toScheme := ⟨z, hzU⟩
  have : IsRegularLocalRing (U.toScheme.presheaf.stalk t) :=
    isRegularLocalRing_stalk_of_smooth (U.ι ≫ (f ≫ M.baseMap)) t
  have ht : IsIso (U.ι.stalkMap t) := (IsOpenImmersion.iff_isIso_stalkMap.mp
    (inferInstanceAs (IsOpenImmersion U.ι))).2 t
  have : IsRegularLocalRing ((M.positive n).presheaf.stalk z) :=
    IsRegularLocalRing.of_ringEquiv ((@asIso _ _ _ _ (U.ι.stalkMap t) ht).commRingCatIsoToRingEquiv.symm)
  obtain ⟨W, _, hzW, hW⟩ := normalization_isIso_near_regular (f ≫ M.baseMap) z
  exact ⟨g ⁻¹ᵁ W, hzW, isIso_pullbackSnd_morphismRestrict v g hW⟩

end Ordinary

#print axioms properIgusaDeck_onAffineOpen
#print axioms normalizedIgusaGeneratorDeck_projection
#print axioms properIgusaDeck_onGeneratorOpen
#print axioms properIgusaStepDeck_underlying_eq
#print axioms properIgusaStepDeck_onAffineOpen
#print axioms properIgusaStepDeck_onGeneratorOpen
#print axioms normalizedIgusaGeneratorProjection_isIso_near_ordinary

end
end Paper63
