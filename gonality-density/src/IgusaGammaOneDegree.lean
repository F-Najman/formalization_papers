import IgusaAllTameExactMass
import Theorem12CongruenceIndexGeometric
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree

/-! # The single-mark map has componentwise degree at most N -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open IgusaTameForgetOne IgusaTameComponents IgusaTameAction IgusaTameCuspInertia
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaMarkedTower NajmanSupersingular.YOneModel
open scoped MatrixGroups

namespace IgusaGammaOne

noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
variable (T : Mark K p N) (h4 : 4 ≤ N)

protected def forgetFirst : T.base ⟶ geometricCurve N K := T.inclusion ≫ forgetOne K N T.tame h4

omit [IsAlgClosed K] [Fact p.Prime] in
include T in
private theorem hGood : ¬ p ∣ N := ((CharP.cast_eq_zero_iff K p N).not.mp T.tame)

include T h4 in
private theorem yOne_isIntegral : IsIntegral (geometricCurve N K) :=
  IgusaTameConnected.yOne_integral K p N h4 (hGood T)

instance forgetFirst_finite : IsFinite (IgusaGammaOne.forgetFirst T h4) := by
  let := (finiteEtale_forgetOne T.tame h4).1
  unfold IgusaGammaOne.forgetFirst
  infer_instance

instance forgetFirst_etale : Etale (IgusaGammaOne.forgetFirst T h4) := by
  let := (finiteEtale_forgetOne T.tame h4).2
  unfold IgusaGammaOne.forgetFirst
  infer_instance

instance forgetFirst_surjective : Surjective (IgusaGammaOne.forgetFirst T h4) := by
  let := yOne_isIntegral T h4
  let := (finiteEtale_forgetOne T.tame h4).1
  let := (finiteEtale_forgetOne T.tame h4).2
  exact IgusaTameConnected.surjective_clopen_restriction (forgetOne K N T.tame h4)
    (componentOpen K N T.tame T.fine T.point) isClosed_connectedComponent
    ⟨T.point, mem_connectedComponent⟩

instance forgetFirst_dominant : IsDominant (IgusaGammaOne.forgetFirst T h4) :=
  ⟨(IgusaGammaOne.forgetFirst T h4).surjective.denseRange⟩

instance forgetFirst_isOver : (IgusaGammaOne.forgetFirst T h4).IsOver (Spec (.of K)) := ⟨by
  change (T.inclusion ≫ forgetOne K N T.tame h4) ≫ structureMap N K = T.baseMap
  rw [Category.assoc, forgetOne_over]⟩

private abbrev Y := fullLevelScheme K N
private abbrev a : Spec (.of K) ⟶ Y (K := K) (N := N) := classifyFullLevel T.marking
private abbrev y : Spec (.of K) ⟶ geometricCurve N K := a T ≫ forgetOne K N T.tame h4

private theorem upper_point_mem (r : ZMod N) :
    (schemeIso T.tame T.fine (upperUnipotent r)).hom T.point ∈ connectedComponent T.point := by
  have h := Theorem12.tameComponent_stable T
    (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide) r)
  exact h

include h4 in
private theorem determinant_scale_eq_one (r : ZMod N) (d : (ZMod N)ˣ)
    (h : (diagIso T.tame T.fine d).hom ((schemeIso T.tame T.fine (upperUnipotent r)).hom T.point) ∈
      connectedComponent T.point) : d = 1 := by
  obtain ⟨c,hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) T.tame h4
  have hinj := (diagonal_componentOrbit_bijective T.tame T.fine hc
    (IgusaAllTame.card_geometric_components (p := p) T.tame h4).ge T.point).1
  apply hinj
  have hu := ConnectedComponents.coe_eq_coe'.mpr (upper_point_mem T r)
  have he := congrArg (diagIso T.tame T.fine d).hom.continuous.connectedComponentsMap hu
  change ConnectedComponents.mk ((diagIso T.tame T.fine d).hom
    ((schemeIso T.tame T.fine (upperUnipotent r)).hom T.point)) =
      ConnectedComponents.mk ((diagIso T.tame T.fine d).hom T.point) at he
  have hh : (diagIso T.tame T.fine (1 : (ZMod N)ˣ)).hom = 𝟙 _ := by
    change (schemeIso T.tame T.fine (secondDiagonal N 1)).hom = 𝟙 _
    rw [map_one, schemeIso_one]
  change ConnectedComponents.mk ((diagIso T.tame T.fine d).hom T.point) =
    ConnectedComponents.mk ((diagIso T.tame T.fine (1 : (ZMod N)ˣ)).hom T.point)
  rw [hh]
  exact he.symm.trans (ConnectedComponents.coe_eq_coe'.mpr h)

private theorem exists_unipotent_of_geometric_fibre (b : Spec (.of K) ⟶ Y (K := K) (N := N))
    (hb : b ≫ forgetOne K N T.tame h4 = y T h4)
    (hc : b (closedPoint K) ∈ connectedComponent T.point) :
    ∃ r : ZMod N, b = a T ≫ (schemeIso T.tame T.fine (upperUnipotent r)).hom := by
  let E := EllObj.mk (Spec (.of K)) (𝟙 _) T.model.equation.toEllipticCurveGeom
  have H := hb.trans (classifyFullLevel_forgetOne T.tame h4 (X := E) T.marking)
  obtain ⟨β,hβ,hβ₁⟩ := exists_mark_of_forgetOne_fibre T.tame h4 (X := E) T.marking b H
  obtain ⟨r,d,hg⟩ := IgusaTameFirstVectorOrbit.exists_upperUnipotent_mul_secondDiagonal_changeMark
    T.tame T.tame (𝟙 _) E.curve T.marking β hβ₁
  have hEq : a T ≫ (schemeIso T.tame T.fine (upperUnipotent r * secondDiagonal N d)).hom = b := by
    exact (classify_changeMark T.tame T.fine (E := E) (upperUnipotent r * secondDiagonal N d)
      T.marking).symm.trans ((congrArg (fun δ => classifyFullLevel (X := E) δ) hg).trans hβ)
  rw [schemeIso_mul, ← Category.assoc] at hEq
  have hd : d = 1 := by
    apply determinant_scale_eq_one T h4 r d
    have H := congrArg (fun g : Spec (.of K) ⟶ Y (K := K) (N := N) => g (closedPoint K)) hEq
    exact H ▸ hc
  refine ⟨r, ?_⟩
  simpa only [hd, map_one, schemeIso_one, Category.comp_id] using hEq.symm

private abbrev fibre := pullback (IgusaGammaOne.forgetFirst T h4) (y T h4)
private abbrev fibreMap : fibre T h4 ⟶ Spec (.of K) := pullback.snd _ _
private abbrev fibrePoints := (𝟙_ (Over (Spec (.of K)))) ⟶ Over.mk (fibreMap T h4)

private def geometricMark (v : fibrePoints T h4) : Spec (.of K) ⟶ Y (K := K) (N := N) :=
  v.left ≫ pullback.fst (IgusaGammaOne.forgetFirst T h4) (y T h4) ≫ T.inclusion

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem geometricMark_injective : Function.Injective (geometricMark T h4) := by
  intro u v h
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply (cancel_mono T.inclusion).mp
    simpa only [geometricMark, Category.assoc] using h
  · exact (Over.w u).trans (Over.w v).symm

private theorem exists_unipotent_of_fibrePoint (v : fibrePoints T h4) :
    ∃ r : ZMod N, geometricMark T h4 v = a T ≫ (schemeIso T.tame T.fine (upperUnipotent r)).hom := by
  apply exists_unipotent_of_geometric_fibre T h4
  · calc
      geometricMark T h4 v ≫ forgetOne K N T.tame h4 =
          v.left ≫ pullback.fst (IgusaGammaOne.forgetFirst T h4) (y T h4) ≫ IgusaGammaOne.forgetFirst T h4 := by
        let j := pullback.fst (IgusaGammaOne.forgetFirst T h4) (y T h4)
        let w := forgetOne K N T.tame h4
        change (v.left ≫ (j ≫ T.inclusion)) ≫ w = v.left ≫ j ≫ T.inclusion ≫ w
        exact (Category.assoc v.left (j ≫ T.inclusion) w).trans
          (congrArg (v.left ≫ ·) (Category.assoc j T.inclusion w))
      _ = y T h4 := by
        have hw : v.left ≫ pullback.snd (IgusaGammaOne.forgetFirst T h4) (y T h4) = 𝟙 _ :=
          Over.w v
        rw [pullback.condition, ← Category.assoc, hw, Category.id_comp]
  · rw [← componentOpen_coe K N T.tame T.fine T.point]
    exact ((pullback.fst (IgusaGammaOne.forgetFirst T h4) (y T h4)) (v.left (closedPoint K))).property

/-- The generic degree of the forgetful morphism on one marked component is at most
`N` because its geometric fibre consists of upper-unipotent translates of one marking. -/
theorem forgetFirst_field_degree_le :
    letI := yOne_isIntegral T h4
    Module.finrank (IgusaGammaOne.forgetFirst T h4).functionFieldMap.hom.fieldRange T.base.functionField ≤ N := by
  let := yOne_isIntegral T h4
  let f := IgusaGammaOne.forgetFirst T h4
  let g := fibreMap T h4
  have hf : Nat.card (fibrePoints T h4) ≤ N := by
    have hn : Nat.card (ZMod N) = N := by rw [Nat.card_eq_fintype_card, ZMod.card]
    let r (v : fibrePoints T h4) := (exists_unipotent_of_fibrePoint T h4 v).choose
    refine (Nat.card_le_card_of_injective r ?_).trans_eq hn
    intro u v h
    apply geometricMark_injective T h4
    exact (exists_unipotent_of_fibrePoint T h4 u).choose_spec.trans
      (congrArg (fun z => a T ≫ (schemeIso T.tame T.fine (upperUnipotent z)).hom) h |>.trans
        (exists_unipotent_of_fibrePoint T h4 v).choose_spec.symm)
  have h₁ : Nat.card (fibrePoints T h4) = g.finrank (closedPoint K) :=
    g.natCard_eq_finrank_of_etale (closedPoint K)
  have h₂ : g.finrank (closedPoint K) = f.finrank (y T h4 (closedPoint K)) :=
    Scheme.Hom.finrank_of_isPullback _ _ _ _ (IsPullback.of_hasPullback f (y T h4)) (closedPoint K)
  have h₃ := f.finrank_eq_finrank_fieldRange_functionFieldMap (y T h4 (closedPoint K))
  rw [← h₃, ← h₂, ← h₁]
  exact hf

#print axioms forgetFirst_field_degree_le

end
end IgusaGammaOne
