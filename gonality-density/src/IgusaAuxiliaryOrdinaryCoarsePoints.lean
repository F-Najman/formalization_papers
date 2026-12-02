import IgusaAuxiliaryOrdinaryCoarseOrbit
import IgusaAuxiliaryOrdinaryTransport
import IgusaAuxiliaryModuliCoarseTame

/-! # The classification by points of the marked positive Igusa scheme -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaTameAction IgusaPrincipalMass IgusaFullLevelUniversal IgusaAuxiliaryModuli IgusaMarkedTower
open IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaChartAction
open IgusaGonality IsLocalRing
open scoped MatrixGroups

namespace IgusaAuxiliaryOrdinary

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p] [NeZero M]
    (T : Mark K p M) (n : ℕ)

private abbrev KSpec (K : Type) [Field K] := Spec (.of K)
local notation "S" => KSpec K
local notation "hS" => Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of K)
local notation "D" => primitiveSectionProblem p hS n
private abbrev model (E : EllipticCurveGeom S) : EllObj S := EllObj.mk S (𝟙 _) E

variable {E F : EllipticCurveGeom (Spec (.of K))}
variable (hE : IsGeometricallyOrdinary E p) (hF : IsGeometricallyOrdinary F p)
private abbrev MarkAt (E : EllipticCurveGeom (Spec (.of K))) (M : ℕ) [NeZero M] :=
  (gamma (Spec (.of K)) M).obj (op (model E))

variable (α : MarkAt E M) (β : MarkAt F M)
variable (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point)
variable (hβ : classifyFullLevel β (closedPoint K) ∈ connectedComponent T.point)

private abbrev decoration (hE : IsGeometricallyOrdinary E p) (g : FullGenerator E p hS n) :
    (D).obj (op (model E)) :=
  (ordinaryDecorationEquiv n E hE).symm g

/-- Classifying point on the actual marked positive Igusa scheme from a full tame
basis on an ordinary elliptic curve and a full-order Verschiebung point. -/
def markedPositivePoint (g : FullGenerator E p hS n) : S ⟶ T.positive n :=
  (primitiveSectionEquivFibre p hS n (componentClassifyFamily T α hα)
    (decoration n hE g).down).1

@[reassoc] theorem markedPositivePoint_projection (g : FullGenerator E p hS n) :
    markedPositivePoint T n hE α hα g ≫ T.projection n = componentSection T α hα :=
  (primitiveSectionEquivFibre p hS n (componentClassifyFamily T α hα)
    (decoration n hE g).down).2

/-- The embedding of the tame action into the joint action uses the identity unit,
and acts exactly by change of the fine universal elliptic family. -/
theorem jointMap_tame_only (hs : T.Stable) (a : SL(2, ZMod M)) :
    T.jointMap hs n (1,a) =
      familyPrimitiveMap p hS n (componentFamilyMap T.tame T.fine T.point hs a) := by
  let C := markedFamily T
  let h := componentChar K M T.tame T.fine T.point p
  let := @IgusaIntegralCover.generator_dense T.base C.curve p _ h n (T.positive_integral n)
    (componentPrimitive_generatorNonempty K M T.tame T.fine p
      T.model.equation T.model.supersingular T.marking n)
  have he : (residualUnit C.curve p h n 1).left = 𝟙 _ :=
    congrArg (fun u : Aut (residualOver C.curve p h n) ↦ u.asIso.hom.left)
      (map_one (residualUnits C.curve p h n))
  change (residualUnit C.curve p h n ((1 : (ZMod (p^(n+1)))ˣ)⁻¹)).left ≫ _ = _
  rw [inv_one, he, Category.id_comp]
  rfl

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- A change of basis and a pointed elliptic comparison carrying that basis identify
the classifying arrows into the universal marked component. -/
private theorem classifying_arrows (hs : T.Stable) (a : SL(2, ZMod M))
    (σ : model E ⟶ model F) (hσ : σ.base = 𝟙 _)
    (hm : (gamma S M).map σ.op β = changeMark (Matrix.SpecialLinearGroup.toGL a) α) :
    componentClassifyFamily T α hα ≫ componentFamilyMap T.tame T.fine T.point hs a =
      σ ≫ componentClassifyFamily T β hβ := by
  have hc : classifyFullLevel (changeMark (Matrix.SpecialLinearGroup.toGL a) α) (closedPoint K)
      ∈ connectedComponent T.point := by
    rw [← hm, classifyFullLevel_map, hσ, Category.id_comp]
    exact hβ
  rw [componentClassifyFamily_changeMark T hs α hα a hc]
  symm
  apply eq_componentClassifyFamily_of_mark T _ hc
  rw [op_comp, Functor.map_comp_apply, componentClassifyFamily_mark]
  exact hm

/-- Over the change of tame marking, equality on the positive Igusa scheme is exactly
preservation of the chosen full-order point by the same elliptic isomorphism. -/
theorem markedPositivePoint_jointMap_iff (hs : T.Stable) (a : SL(2, ZMod M))
    (σ : model E ⟶ model F) (hσ : σ.base = 𝟙 _)
    (hm : (gamma S M).map σ.op β = changeMark (Matrix.SpecialLinearGroup.toGL a) α)
    (g : FullGenerator E p hS n) (g' : FullGenerator F p hS n) :
    markedPositivePoint T n hE α hα g ≫ T.jointMap hs n (1,a) =
      markedPositivePoint T n hF β hβ g' ↔
      generatorPoint n g ≫ generatorTwistMap n σ = generatorPoint n g' := by
  let d := (decoration n hE g).down
  let d' := (decoration n hF g').down
  let u := componentClassifyFamily T α hα
  let v := componentClassifyFamily T β hβ
  let b := componentFamilyMap T.tame T.fine T.point hs a
  have hab : u ≫ b = σ ≫ v := classifying_arrows T α β hα hβ hs a σ hσ hm
  have hg := generatorDecoration_map_iff n hE hF σ g g'
  rw [hσ, Category.id_comp] at hg
  rw [← hg, jointMap_tame_only]
  change ((d.1 ≫ familyPrimitiveMap p hS n u) ≫ familyPrimitiveMap p hS n b =
      d'.1 ≫ familyPrimitiveMap p hS n v) ↔
    ULift.up (pullbackPrimitiveSection p hS n σ d') = ULift.up d
  rw [Category.assoc, ← familyPrimitiveMap_comp, hab, familyPrimitiveMap_comp, ← Category.assoc,
    ULift.up.injEq]
  constructor
  · intro h
    apply Subtype.ext
    apply (familyPrimitiveMap_isPullback p hS n (σ ≫ v)).hom_ext
    · rw [familyPrimitiveMap_comp, ← Category.assoc, ← Category.assoc,
        pullbackPrimitiveSection_fac, hσ, Category.id_comp, h]
    · exact (pullbackPrimitiveSection p hS n σ d').2.trans d.2.symm
  · intro h
    rw [← h, pullbackPrimitiveSection_fac, hσ, Category.id_comp]

set_option maxHeartbeats 1500000 in
/-- An ordinary rational point of the fine positive scheme is classified by the
full marking and the actual Verschiebung generator of its elliptic fibre. -/
theorem exists_markedPositivePoint_of_ordinary (a : S ⟶ T.positive n)
    (ha : a ≫ (T.positive n ↘ S) = 𝟙 _)
    (hOrd : IsGeometricallyOrdinary ((markedFamily T).curve.baseChange (a ≫ T.projection n)) p) :
    let E := (markedFamily T).curve.baseChange (a ≫ T.projection n)
    ∃ (α : MarkAt E M) (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point)
      (g : FullGenerator E p hS n), markedPositivePoint T n hOrd α hα g = a := by
  let t := a ≫ T.projection n
  let X := markedFamily T
  let E := X.curve.baseChange t
  change ∃ (α : MarkAt E M) (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point)
    (g : FullGenerator E p hS n), markedPositivePoint T n hOrd α hα g = a
  let P := FamilyPullback.canonical X.curve t
  let f : model E ⟶ X :=
    { base := t
      base_structureMap := by
        change t ≫ T.inclusion ≫ (universalFamily K M T.tame T.fine).structureMap = 𝟙 _
        rw [universalFamily_structureMap]
        exact (Category.assoc a (T.projection n) T.baseMap).trans ha
      total := P.proj
      isPullback := P.cartesian
      zero_total := P.zero }
  let α : MarkAt E M := (gamma S M).map f.op (componentUniversalMark T)
  let u := (universalFamily K M T.tame T.fine).baseChangeFunctorHom (Over.mk T.inclusion)
  have he : α = (gamma S M).map (f ≫ u).op (universalMark K M T.tame T.fine) := by
    rw [op_comp, Functor.map_comp_apply]
    rfl
  have hc : classifyFullLevel α = t ≫ T.inclusion := by
    rw [he, classifyFullLevel_map, classify_universalMark]
    change (t ≫ T.inclusion) ≫ 𝟙 _ = _
    exact Category.comp_id _
  have hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point := by
    rw [hc]
    exact (t (closedPoint K)).property
  have hf : componentClassifyFamily T α hα = f :=
    (eq_componentClassifyFamily_of_mark T α hα f rfl).symm
  let z : {z : S ⟶ primitiveScheme p hS X n //
      z ≫ structureMap X.curve p (ellipticChar p hS X) n = f.base} := ⟨a,rfl⟩
  let e := primitiveSectionEquivFibre p hS n f
  let s := e.symm z
  let g := ordinaryDecorationEquiv n E hOrd (ULift.up s)
  refine ⟨α,hα,g,?_⟩
  have hg : decoration n hOrd g = ULift.up s := (ordinaryDecorationEquiv n E hOrd).symm_apply_apply _
  change (decoration n hOrd g).down.1 ≫ familyPrimitiveMap p hS n
    (componentClassifyFamily T α hα) = a
  rw [hg, hf]
  exact congrArg Subtype.val (e.apply_symm_apply z)

#print axioms markedPositivePoint_projection
#print axioms markedPositivePoint_jointMap_iff
#print axioms exists_markedPositivePoint_of_ordinary

end
end IgusaAuxiliaryOrdinary
