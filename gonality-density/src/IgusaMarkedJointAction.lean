import IgusaTameActionComponent
import IgusaTameActionJoint
import IgusaMarkedTower
import IgusaJointQuotientBounds
import IgusaLevelThreeSymmetry

/-! # The joint marking action on the primitive field of a stable component -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaFullLevelUniversal IgusaPrimitiveChart IgusaPrimitiveDivisor
open IgusaChartAction IgusaOrdinaryScheme IgusaGonality IgusaMarkedTower
open scoped MatrixGroups IntermediateField
namespace IgusaMarkedTower.Mark
noncomputable section
universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
    (T : Mark K p N)

abbrev Stable := StabilizesComponent T.tame T.fine T.point
private abbrev X := componentFamily K N T.tame T.fine T.point
private abbrev c := componentChar K N T.tame T.fine T.point p
private abbrev b (hs : T.Stable) (g : SL(2, ZMod N)) := componentMap T.tame T.fine T.point hs g
private abbrev F (hs : T.Stable) (g : SL(2, ZMod N)) := componentFamilyMap T.tame T.fine T.point hs g
private abbrev Q (hs : T.Stable) (g : SL(2, ZMod N)) : FamilyPullback T.X.curve T.X.curve (T.b hs g) :=
  ⟨(T.F hs g).total, (T.F hs g).isPullback, (T.F hs g).zero_total⟩
private abbrev f (hs : T.Stable) (n : ℕ) (g : SL(2, ZMod N)) : T.positive n ⟶ T.positive n :=
  primitiveProjection (T.Q hs g) p T.c n
private instance base_iso (hs : T.Stable) (g : SL(2, ZMod N)) : IsIso (T.b hs g) :=
  (componentIso T.tame T.fine T.point hs g).isIso_hom
private instance f_iso (hs : T.Stable) (n : ℕ) (g : SL(2, ZMod N)) : IsIso (T.f hs n g) :=
  (primitiveProjection_isPullback (T.Q hs g) p T.c n).isIso_fst_of_isIso (T.base_iso hs g)

omit [IsAlgClosed K] in
private theorem f_mul (hs : T.Stable) (n : ℕ) (g h : SL(2, ZMod N)) :
    T.f hs n (g*h) = T.f hs n g ≫ T.f hs n h :=
  primitiveProjection_comp p (componentMap_mul T.tame T.fine T.point hs g h) _ _ _
    (congrArg EllObj.Hom.total (componentFamilyMap_mul T.tame T.fine T.point hs g h)) T.c n

omit [IsAlgClosed K] in
private theorem f_one (hs : T.Stable) (n : ℕ) : T.f hs n 1 = 𝟙 _ := by
  apply (cancel_mono (T.f hs n 1)).mp
  simpa only [one_mul, Category.id_comp] using (T.f_mul hs n 1 1).symm

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem b_neg (hs : T.Stable) : T.b hs (-1) = 𝟙 _ := by
  apply (cancel_mono T.inclusion).mp
  simp only [b, componentMap_over, schemeIso_negOne, Category.id_comp, Category.comp_id]

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem F_neg (hs : T.Stable) : T.F hs (-1) = familyNeg T.X := by
  symm
  let i := (universalFamily K N T.tame T.fine).baseChangeFunctorHom (Over.mk T.inclusion)
  refine EllObj.Hom.eq_lift _ _ _ (componentMap_over T.tame T.fine T.point hs (-1)) _ ?_ ?_
  · rw [familyMap_negOne]
    apply EllObj.hom_ext
    exact EllipticCurveGeom.neg_comp_of_isPullback i.isPullback i.zero_total
  · exact (T.b_neg hs).symm

private instance gen_dense (n : ℕ) : IsSchemeTheoreticallyDominant (fromGeneratorOpen T.X.curve p T.c n) := by
  have hg : Nonempty (generators T.X.curve p T.c n) :=
    componentPrimitive_generatorNonempty K N T.tame T.fine p T.model.equation T.model.supersingular T.marking n
  exact @IgusaIntegralCover.generator_dense T.base T.X.curve p _ T.c n (T.positive_integral n) hg

private abbrev unitMap (n : ℕ) (u : (ZMod (p^(n+1)))ˣ) : T.positive n ⟶ T.positive n :=
  (residualUnit T.X.curve p T.c n u).left

private theorem f_neg (hs : T.Stable) (n : ℕ) : T.f hs n (-1) = T.unitMap n (-1) := by
  apply (cancel_mono (primitiveIdeal T.X.curve p T.c n).subschemeι).mp
  exact (primitiveProjection_neg p (T.b_neg hs) (T.Q hs (-1))
    (congrArg EllObj.Hom.total (T.F_neg hs)) T.c n).trans
    (residualUnit_negOne_subschemeι T.X.curve p T.c n).symm

private theorem unit_rev_mul (n : ℕ) (u v : (ZMod (p^(n+1)))ˣ) :
    T.unitMap n (u*v) = T.unitMap n v ≫ T.unitMap n u :=
  congrArg (fun a : Aut (residualOver T.X.curve p T.c n) => a.asIso.hom.left)
    (map_mul (residualUnits T.X.curve p T.c n) u v)

private theorem unit_one (n : ℕ) : T.unitMap n 1 = 𝟙 _ :=
  congrArg (fun a : Aut (residualOver T.X.curve p T.c n) => a.asIso.hom.left)
    (map_one (residualUnits T.X.curve p T.c n))

/-- The scheme map whose pullback acts on functions. Inversion in the unit factor
matches the inverse pullback convention for the deck transformations. -/
def jointMap (hs : T.Stable) (n : ℕ) (g : LevelGroup p (n+1) N) : T.positive n ⟶ T.positive n :=
  T.unitMap n g.1⁻¹ ≫ T.f hs n g.2

theorem jointMap_mul (hs : T.Stable) (n : ℕ) (g h : LevelGroup p (n+1) N) :
    T.jointMap hs n (g*h) = T.jointMap hs n g ≫ T.jointMap hs n h := by
  have hc := primitiveProjection_residualUnit T.X.curve p T.c n (T.Q hs g.2) h.1⁻¹
  change T.f hs n g.2 ≫ T.unitMap n h.1⁻¹ = T.unitMap n h.1⁻¹ ≫ T.f hs n g.2 at hc
  simp only [jointMap, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, T.unit_rev_mul, T.f_mul,
    Category.assoc, ← Category.assoc (T.f hs n g.2), hc]

theorem jointMap_one (hs : T.Stable) (n : ℕ) : T.jointMap hs n 1 = 𝟙 _ := by
  simp only [jointMap, Prod.fst_one, Prod.snd_one, inv_one, T.unit_one, T.f_one, Category.id_comp]

theorem jointMap_neg (hs : T.Stable) (n : ℕ) : T.jointMap hs n (diagonalSign p (n+1) N) = 𝟙 _ := by
  change T.unitMap n (-1 : (ZMod (p^(n+1)))ˣ)⁻¹ ≫ T.f hs n (-1) = _
  rw [T.f_neg, ← T.unit_rev_mul, mul_inv_cancel, T.unit_one]

def jointIso (hs : T.Stable) (n : ℕ) (g : LevelGroup p (n+1) N) : T.positive n ≅ T.positive n where
  hom := T.jointMap hs n g
  inv := T.jointMap hs n g⁻¹
  hom_inv_id := by rw [← T.jointMap_mul, mul_inv_cancel, T.jointMap_one]
  inv_hom_id := by rw [← T.jointMap_mul, inv_mul_cancel, T.jointMap_one]

private theorem jointMap_over (hs : T.Stable) (n : ℕ) (g : LevelGroup p (n+1) N) :
    T.jointMap hs n g ≫ T.projection n ≫ T.baseMap = T.projection n ≫ T.baseMap := by
  have ht : T.f hs n g.2 ≫ T.projection n = T.projection n ≫ T.b hs g.2 :=
    (primitiveProjection_isPullback (T.Q hs g.2) p T.c n).w
  have hb : T.b hs g.2 ≫ T.baseMap = T.baseMap := by
    let m : IgusaPrincipalMass.fullLevelScheme K N ⟶ Spec (.of K) := (IgusaPrincipalMass.fullLevelSchemeOver K N T.tame T.fine).hom
    let a := (schemeIso T.tame T.fine (Matrix.SpecialLinearGroup.toGL g.2)).hom
    have H : T.b hs g.2 ≫ T.inclusion = T.inclusion ≫ a := componentMap_over T.tame T.fine T.point hs g.2
    have H' : a ≫ m = m := schemeIso_over T.tame T.fine _
    change T.b hs g.2 ≫ T.inclusion ≫ m = T.inclusion ≫ m
    rw [← Category.assoc, H, Category.assoc, H']
  have hu : T.unitMap n g.1⁻¹ ≫ T.projection n = T.projection n := Over.w _
  rw [jointMap, Category.assoc, ← Category.assoc (T.f hs n g.2), ht, Category.assoc, hb,
    ← Category.assoc, hu]

/-- Pullback of rational functions for the actual unit and determinant-one changes of marking. -/
def jointFieldAction (hs : T.Stable) (n : ℕ) :
    LevelGroup p (n+1) N →* ((T.positive n).functionField ≃ₐ[K] (T.positive n).functionField) where
  toFun g := {
    __ := (T.jointIso hs n g).hom.functionFieldEquiv
    commutes' := fun a => by
      let _ : (T.jointIso hs n g).hom.IsOver (Spec (.of K)) := ⟨T.jointMap_over hs n g⟩
      exact (T.jointIso hs n g).hom.functionFieldMap_algebraMap K a }
  map_one' := by
    ext x
    change (T.jointIso hs n 1).hom.functionFieldMap x = x
    simp only [jointIso, T.jointMap_one, Scheme.Hom.functionFieldMap_id, CommRingCat.id_apply]
  map_mul' g h := by
    ext x
    change (T.jointIso hs n (g*h)).hom.functionFieldMap x =
      (T.jointIso hs n g).hom.functionFieldMap ((T.jointIso hs n h).hom.functionFieldMap x)
    have hcomp : (T.jointIso hs n (g*h)).hom = (T.jointIso hs n g).hom ≫ (T.jointIso hs n h).hom :=
      T.jointMap_mul hs n g h
    simp only [hcomp, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]

theorem jointFieldAction_sign (hs : T.Stable) (n : ℕ) : T.jointFieldAction hs n (diagonalSign p (n+1) N) = 1 := by
  ext x
  change (T.jointIso hs n _).hom.functionFieldMap x = x
  simp only [jointIso, T.jointMap_neg, Scheme.Hom.functionFieldMap_id, CommRingCat.id_apply]

omit [Fact p.Prime] in
/-- The full tame SL₂ action preserves each of the two Hesse components. -/
theorem levelThreeStable {k : Type} [Field k] [IsAlgClosed k] (M : Mark k p 3) : M.Stable :=
  stabilizesComponent_of_componentAction_eq_one M.tame M.fine M.point
    (IgusaLevelThreeSymmetry.permutation_eq_one (IgusaHesseComponent.card_connectedComponents M.tame) _)


end
end IgusaMarkedTower.Mark
