import IgusaAuxiliaryOrdinaryCoarsePoints
import IgusaAuxiliaryAffineCurve

/-! # The affine quotient points classify ordinary small-level Igusa data -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaTameAction IgusaPrincipalMass IgusaAuxiliaryModuli IgusaMarkedTower
open IgusaOrdinaryScheme IgusaGonality IgusaAuxiliaryCurve IsLocalRing
open scoped MatrixGroups

namespace IgusaAuxiliaryOrdinary

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [IsAlgClosed K] {p N M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero N] [NeZero M] (T : Mark K p M) (hNM : N ∣ M) (n : ℕ)

private abbrev KSpec (K : Type) [Field K] := Spec (.of K)
local notation "S" => KSpec K
local notation "hS" => Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of K)
local notation "hs" => Theorem12.tameComponent_stable T
local notation "r" => tameReduction p (n+1) hNM
private abbrev model (E : EllipticCurveGeom S) : EllObj S := EllObj.mk S (𝟙 _) E

variable {E F : EllipticCurveGeom (Spec (.of K))}
variable (hE : IsGeometricallyOrdinary E p) (hF : IsGeometricallyOrdinary F p)
private abbrev MarkAt (E : EllipticCurveGeom (Spec (.of K))) (M : ℕ) [NeZero M] :=
  (gamma (Spec (.of K)) M).obj (op (model E))

variable (α : MarkAt E M) (β : MarkAt F M)
variable (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point)
variable (hβ : classifyFullLevel β (closedPoint K) ∈ connectedComponent T.point)

local notation "bot" => (⊥ : Subgroup (LevelGroup p (n+1) N))

/-- The point of the actual finite affine quotient defined by a fine auxiliary lift
of the ordinary Igusa object. -/
def coarsePositivePoint (g : FullGenerator E p hS n) :
    S ⟶ affineQuotient T hNM (n+1) bot :=
  markedPositivePoint T n hE α hα g ≫ affineProjection T hNM (n+1) bot

variable (hN : (N : K) ≠ 0) (h4M : 4 ≤ M)
local notation "R" => restrictLevel hNM hN T.tame

include h4M in
/-- Equality in the actual affine quotient is exactly isomorphism of the ordinary
elliptic curves with their retained tame marking and their full-order Igusa point. -/
theorem coarsePositivePoint_eq_iff (g : FullGenerator E p hS n) (g' : FullGenerator F p hS n) :
    coarsePositivePoint T hNM n hE α hα g = coarsePositivePoint T hNM n hF β hβ g' ↔
      ∃ f : model E ≅ model F, f.hom.base = 𝟙 _ ∧
        generatorPoint n g ≫ generatorTwistMap n f.hom = generatorPoint n g' ∧
        (gamma S N).map f.hom.op ((R).app _ β) = (R).app _ α := by
  let a := markedPositivePoint T n hE α hα g
  let b := markedPositivePoint T n hF β hβ g'
  let H := ordinary_low_iso_iff_orbit n hE hF hNM hN T.tame h4M T.point α β hα hβ g g'
  change a ≫ affineSchemeQuotientπ _ = b ≫ affineSchemeQuotientπ _ ↔ _
  rw [affineSchemeQuotientπ_geometric_fibre (presentationAction T hNM (n+1) bot) a b]
  constructor
  · rintro ⟨k, hk⟩
    have hr : r k.1 = 1 := k.property
    have hki : r k.1⁻¹ = 1 := by rw [map_inv, hr, inv_one]
    have hunit : (k.1⁻¹).1 = 1 := congrArg (fun g : LevelGroup p (n+1) N ↦ g.1) hki
    have hi : k.1⁻¹ = (1,(k.1⁻¹).2) := Prod.ext hunit rfl
    change a ≫ T.jointMap hs n k.1⁻¹ = b at hk
    rw [hi] at hk
    have hb := congrArg (· ≫ T.projection n) hk
    have hb' : (componentSection T α hα) ≫ componentMap T.tame T.fine T.point hs (k.1⁻¹).2 =
        componentSection T β hβ := by
      rw [Category.assoc, projection_jointMap, ← Category.assoc] at hb
      simpa only [a, b, markedPositivePoint_projection] using hb
    have he := congrArg (· ≫ T.inclusion) hb'
    have hc : classifyFullLevel (changeMark (Matrix.SpecialLinearGroup.toGL (k.1⁻¹).2) α) =
        classifyFullLevel β := by
      rw [classify_changeMark]
      simpa only [Category.assoc, componentMap_over, componentSection_inclusion_assoc,
        componentSection_inclusion] using he
    obtain ⟨f, hf, hm⟩ := (classifyFullLevel_eq_iff T.tame T.fine rfl rfl
      (changeMark (Matrix.SpecialLinearGroup.toGL (k.1⁻¹).2) α) β (𝟙 _)).mp
      (hc.trans (Category.id_comp _).symm)
    have hgen := (markedPositivePoint_jointMap_iff T n hE hF α β hα hβ hs
      (k.1⁻¹).2 f hf hm g g').mp hk
    have : IsIso f := (EllObj.isIso_iff_isIso_base _ f).mpr (by rw [hf]; infer_instance)
    exact H.mpr ⟨⟨k.1⁻¹,hki⟩,asIso f,hf,hgen,hm⟩
  · intro h
    obtain ⟨k,f,hf,hgen,hm⟩ := H.mp h
    have hr : r k.1 = 1 := k.property
    let l : (bot).comap r := ⟨k.1⁻¹, by
      change r k.1⁻¹ = 1
      rw [map_inv, hr, inv_one]⟩
    refine ⟨l, ?_⟩
    change a ≫ T.jointMap hs n (k.1⁻¹)⁻¹ = b
    have hunit : k.1.1 = 1 := congrArg (fun g : LevelGroup p (n+1) N ↦ g.1) hr
    rw [inv_inv, show k.1 = (1,k.1.2) from Prod.ext hunit rfl]
    exact (markedPositivePoint_jointMap_iff T n hE hF α β hα hβ hs
      k.1.2 f.hom hf hm g g').mpr hgen

omit [NeZero N] in
/-- Every rational point in the affine quotient with an ordinary fine lift is
classified by the marking and the actual Igusa generator of that elliptic fibre. -/
theorem exists_coarsePositivePoint_of_ordinary
    (z : S ⟶ affineQuotient T hNM (n+1) bot)
    (hz : z ≫ (affineQuotient T hNM (n+1) bot ↘ S) = 𝟙 _)
    (a : S ⟶ T.positive n) (ha : a ≫ affineProjection T hNM (n+1) bot = z)
    (hOrd : IsGeometricallyOrdinary ((markedFamily T).curve.baseChange (a ≫ T.projection n)) p) :
    let E := (markedFamily T).curve.baseChange (a ≫ T.projection n)
    ∃ (α : MarkAt E M) (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point)
      (g : FullGenerator E p hS n), coarsePositivePoint T hNM n hOrd α hα g = z := by
  have hw : affineProjection T hNM (n+1) bot ≫ (affineQuotient T hNM (n+1) bot ↘ S) =
      (T.positive n ↘ S) := (projectionOver T hNM (n+1) bot).1
  have haK : a ≫ (T.positive n ↘ S) = 𝟙 _ := by
    rw [← hw, ← Category.assoc, ha, hz]
  obtain ⟨α,hα,g,hg⟩ := exists_markedPositivePoint_of_ordinary T n a haK hOrd
  exact ⟨α,hα,g, (congrArg (· ≫ affineProjection T hNM (n+1) bot) hg).trans ha⟩

variable (hsmall : N = 1 ∨ N = 2)
local notation "liftMark" => small_level_lift_in_component (p := p) hNM hN T.tame h4M hsmall T.point

/-- Classify an ordinary object specified solely by its retained small marking and
its Verschiebung generator. Any fine lift on this component gives the same point. -/
def ordinaryClassify (b : MarkAt E N) (g : FullGenerator E p hS n) :
    S ⟶ affineQuotient T hNM (n+1) bot :=
  coarsePositivePoint T hNM n hE (liftMark E b).choose (liftMark E b).choose_spec.2 g

theorem ordinaryClassify_eq_iff (b : MarkAt E N) (c : MarkAt F N)
    (g : FullGenerator E p hS n) (g' : FullGenerator F p hS n) :
    ordinaryClassify T hNM n hE hN h4M hsmall b g =
      ordinaryClassify T hNM n hF hN h4M hsmall c g' ↔
      ∃ f : model E ≅ model F, f.hom.base = 𝟙 _ ∧
        generatorPoint n g ≫ generatorTwistMap n f.hom = generatorPoint n g' ∧
        (gamma S N).map f.hom.op c = b := by
  let a := liftMark E b
  let d := liftMark F c
  have ha : (R).app (op (model E)) a.choose = b := a.choose_spec.1
  have hd : (R).app (op (model F)) d.choose = c := d.choose_spec.1
  unfold ordinaryClassify
  rw [coarsePositivePoint_eq_iff T hNM n hE hF _ _ _ _ hN h4M,
    ha, hd]

theorem ordinaryClassify_restrict (g : FullGenerator E p hS n) :
    ordinaryClassify T hNM n hE hN h4M hsmall ((R).app _ α) g =
      coarsePositivePoint T hNM n hE α hα g := by
  let a := liftMark E ((R).app _ α)
  have he : (R).app (op (model E)) a.choose = (R).app _ α := a.choose_spec.1
  unfold ordinaryClassify
  rw [coarsePositivePoint_eq_iff T hNM n hE hE _ _ _ _ hN h4M, he]
  exact (coarsePositivePoint_eq_iff T hNM n hE hE α α hα hα hN h4M g g).mp rfl

/-- On the ordinary locus, every point of the affine quotient is the image of
an independently specified small marking and a generator of exact order. -/
theorem ordinaryClassify_surjective_on_ordinary
    (z : S ⟶ affineQuotient T hNM (n+1) bot)
    (hz : z ≫ (affineQuotient T hNM (n+1) bot ↘ S) = 𝟙 _)
    (a : S ⟶ T.positive n) (ha : a ≫ affineProjection T hNM (n+1) bot = z)
    (hOrd : IsGeometricallyOrdinary ((markedFamily T).curve.baseChange (a ≫ T.projection n)) p) :
    let E := (markedFamily T).curve.baseChange (a ≫ T.projection n)
    ∃ (b : MarkAt E N) (g : FullGenerator E p hS n),
      ordinaryClassify T hNM n hOrd hN h4M hsmall b g = z := by
  obtain ⟨α, hα, g, hg⟩ := exists_coarsePositivePoint_of_ordinary T hNM n z hz a ha hOrd
  exact ⟨(R).app _ α, g, (ordinaryClassify_restrict T hNM n hOrd α hα hN h4M hsmall g).trans hg⟩

#print axioms ordinaryClassify_surjective_on_ordinary
#print axioms ordinaryClassify_eq_iff
#print axioms coarsePositivePoint_eq_iff
#print axioms exists_coarsePositivePoint_of_ordinary

end
end IgusaAuxiliaryOrdinary
