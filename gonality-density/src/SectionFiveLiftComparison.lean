import SectionFiveLiftCount
import SectionFiveForgetfulOpen
import RationalYOneCompactification
import SporadicIsogenyDescent
import SupersingularGonality

/-!
# Geometric fibres of the rational forgetful morphism

The second projection of the product model identifies its geometric points
with points of the universal Tate model. Under this identification the
scheme morphism lowering the level acts by multiplying the marking.
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom WeierstrassCurve
open TauCeti.AlgebraicGeometry.UniversalTate
open NajmanSupersingular.YOneModel SporadicIsogenyDescent
open NajmanSupersingular (pullbackMarked)
open GonalitySectionFive SectionFiveForgetfulOpen

namespace GonalitySectionFive

noncomputable section

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

private abbrev ratBase := Spec (.of ℚ)

private def specRat (F : Type) [Field F] [CharZero F] : Spec (.of F) ⟶ ratBase :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ F))

omit [DecidableEq F] in
private theorem eq_specRat (a : Spec (.of F) ⟶ ratBase) : a = specRat F := by
  rw [← Spec.preimage_inj, CommRingCat.hom_ext_iff]
  exact Subsingleton.elim _ _

private abbrev rationalCurveFamily (W : WeierstrassCurve F) [W.IsElliptic] : EllObj ratBase :=
  ⟨Spec (.of F), specRat F, W.toEllipticCurveGeom⟩

omit [DecidableEq F] in
private theorem rationalClassifying_forgetBase_eq {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    {W : WeierstrassCurve F} [W.IsElliptic]
    (f : rationalCurveFamily W ⟶ levelFamily N ratBase)
    (g : curveFamily F W ⟶ levelFamily N (baseField F))
    (hp : pullbackMarked ratBase f = pullbackMarked (baseField F) g) :
    f.base ≫ forgetBase N ratBase = g.base ≫ forgetBase N (baseField F) := by
  let g' := g ≫ EllObj.yOneι (baseField F) N
  let fg := EllObj.homProdCurveEquiv (curveFamily F W) g'
  have hcoords : fg.val.1 =
      (g.base ≫ forgetBase N (baseField F)) ≫ yOneι N := by
    rw [EllObj.homProdCurveEquiv_apply_fst, Category.assoc, forgetBase_comp, ← Category.assoc]
    rfl
  apply forgetBase_eq_of_classifying N hN f _ fg.val.2
  · exact hcoords ▸ fg.property.1
  · exact hcoords ▸ fg.property.2
  · have hg : pullbackMarked (baseField F) g =
        pointsPullback g'.isPullback g'.zero_total (EllObj.universalTatePoint (baseField F)) :=
      (pointsPullback_comp _ _ _ _ _).symm
    have h := (EllObj.pointsPullback_prodCurvePoint_eq_iff g' pointHom
      (pullbackMarked (baseField F) g)).mp hg.symm
    rw [hp, ← hcoords]
    exact h

private def yOneRationalPointsEquiv (N : ℕ) :
    (Spec (.of F) ⟶ rationalYOne N) ≃ (Spec (.of F) ⟶ yOne N) where
  toFun x := x ≫ prod.snd
  invFun x := prod.lift (specRat F) x
  left_inv x := by
    apply prod.hom_ext
    · rw [prod.lift_fst, eq_specRat (x ≫ prod.fst)]
    · exact prod.lift_snd _ _
  right_inv x := prod.lift_snd _ _

omit [CharZero F] in
private theorem yOnePointedClass_eq_of_classifying {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    {W : WeierstrassCurve F} [W.IsElliptic] (P : W.toAffine.Point) (hP : addOrderOf P = N)
    (f : curveFamily F W ⟶ levelFamily N (baseField F))
    (hf : pullbackMarked (baseField F) f = geomPoint F W P) :
    yOnePointedClass hN (f.base ≫ forgetBase N (baseField F)) =
      ⟦⟨⟨W, P⟩, (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨inferInstance, hP⟩⟩⟧ := by
  apply (PointedWeierstrassCurve.exactOrderQuotientEquivTateNormalForm F hN).injective
  apply Subtype.ext
  simp only [yOnePointedClass, Equiv.trans_apply, Equiv.apply_symm_apply,
    PointedWeierstrassCurve.coe_exactOrderQuotientEquivTateNormalForm_mk]
  exact classifiedTateCoefficients N F hN P hP f hf

/-- On field points, the rational forgetful morphism acts by the same level-lowering operation
as the modular classification of actual pointed elliptic curves. -/
theorem rationalForgetful_comp_snd {N d : ℕ} [NeZero N] [NeZero d] [NeZero (N * d)]
    (hN : 4 ≤ N) (hd : 0 < d) (hNd : 4 ≤ N * d)
    (x : Spec (.of F) ⟶ rationalYOne (N * d)) :
    (x ≫ forgetful N d hN hd) ≫ prod.snd =
      lowerYOneLevelOnPoints (M := d) hN hNd (x ≫ prod.snd) := by
  let xF : baseField F ⟶ geometricCurve (N * d) F :=
    prod.lift (𝟙 (baseField F)) (x ≫ prod.snd) ≫ (productIso (N * d) (baseField F)).inv
  have hxF : xF ≫ structureMap (N * d) F = 𝟙 _ := by
    dsimp only [xF]
    rw [← productIso_hom_fst, Category.assoc, Iso.inv_hom_id_assoc, prod.lift_fst]
  have hxF' : xF ≫ forgetBase (N * d) (baseField F) = x ≫ prod.snd := by
    dsimp only [xF]
    rw [← productIso_hom_snd, Category.assoc, Iso.inv_hom_id_assoc, prod.lift_snd]
  obtain ⟨P, f, hP, hf, he⟩ := exists_classifying_of_fieldPoint (N * d) F hNd xF hxF
  let W := pointTateCurve (N * d) F xF
  have h := geomPoint_exactOrder (N * d) F hP
  obtain ⟨g, hg, _⟩ := EllObj.existsUnique_hom_yOne (B := ratBase)
    (X := rationalCurveFamily W) hNd h
  have hg' : pullbackMarked ratBase g = geomPoint F W P :=
    (pointsPullback_comp _ _ _ _ _).symm.trans hg
  have he' : g.base ≫ (productIso (N * d) ratBase).hom = x := by
    apply prod.hom_ext
    · change _ = x ≫ prod.fst
      rw [eq_specRat ((g.base ≫ (productIso (N * d) ratBase).hom) ≫ prod.fst),
        eq_specRat (x ≫ prod.fst)]
    · change _ = x ≫ prod.snd
      rw [Category.assoc]
      change g.base ≫ (prod.lift _ _ ≫ prod.snd) = x ≫ prod.snd
      rw [prod.lift_snd, rationalClassifying_forgetBase_eq hNd g f (hg'.trans hf.symm), he, hxF']
  let f' := f ≫ forgetfulFamily (B := baseField F) hN hd
  let g' := g ≫ forgetfulFamily (B := ratBase) hN hd
  have hf' : pullbackMarked (baseField F) f' = geomPoint F W (d • P) := by
    have hmark : pullbackMarked (baseField F) f' = (pullbackMarked (baseField F) f) ^ d :=
      forgetfulFamily_comp_marking hN hd f
    rw [hmark, hf, geomPoint, geomPoint, ofAdd_nsmul, map_pow]
  have hg'' : pullbackMarked ratBase g' = geomPoint F W (d • P) := by
    have hmark : pullbackMarked ratBase g' = (pullbackMarked ratBase g) ^ d :=
      forgetfulFamily_comp_marking hN hd g
    rw [hmark, hg', geomPoint, geomPoint, ofAdd_nsmul, map_pow]
  have hcomp : (x ≫ forgetful N d hN hd) ≫ prod.snd =
      f'.base ≫ forgetBase N (baseField F) := by
    rw [← he', forgetful]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    change g.base ≫ (forgetfulFamily (B := ratBase) hN hd).base ≫
      (prod.lift _ _ ≫ prod.snd) = _
    rw [prod.lift_snd]
    exact rationalClassifying_forgetBase_eq hN g' f' (hg''.trans hf'.symm)
  have hP' : addOrderOf (d • P) = N := by
    have hdP : d ∣ addOrderOf P := hP.symm ▸ dvd_mul_left d N
    rw [addOrderOf_nsmul_of_dvd hd.ne' hdP, hP, Nat.mul_div_cancel _ hd]
  have hsource : x ≫ prod.snd = f.base ≫ forgetBase (N * d) (baseField F) :=
    hxF'.symm.trans (congrArg (fun z ↦ z ≫ forgetBase (N * d) (baseField F)) he.symm)
  rw [hcomp]
  apply (yOnePointedClass (F := F) hN).injective
  rw [yOnePointedClass_eq_of_classifying hN (d • P) hP' f' hf',
    lowerYOneLevelOnPoints, Equiv.apply_symm_apply, hsource,
    yOnePointedClass_eq_of_classifying hNd P hP f hf, MulActionHom.orbitRelQuotientMap_mk]
  rfl

/-- Transfer a count on marked elliptic curves to the geometric fibres of the rational scheme map. -/
theorem natCard_rationalForgetfulFiber_of_markingCount {a d t : ℕ} [NeZero a] [NeZero d] [NeZero (a*d)]
    (ha : 4 ≤ a) (hd : 0 < d) (had : 4 ≤ a*d)
    (count : ∀ (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point), addOrderOf P = a →
      Nat.card {Q : W.toAffine.Point // addOrderOf Q = a*d ∧ d • Q = P} = t)
    (y : Spec (.of F) ⟶ rationalYOne a) :
    Nat.card {x : Spec (.of F) ⟶ rationalYOne (a*d) // x ≫ forgetful a d ha hd = y} = t := by
  let e := yOneRationalPointsEquiv (F := F) a
  let e' := yOneRationalPointsEquiv (F := F) (a * d)
  have ef : {x : Spec (.of F) ⟶ rationalYOne (a * d) //
      x ≫ forgetful a (d) ha hd = y} ≃
      {x : Spec (.of F) ⟶ yOne (a * d) //
        lowerYOneLevelOnPoints (M := d) ha
          had x = e y} :=
    Equiv.subtypeEquiv e' fun x ↦ by
      rw [← e.injective.eq_iff]
      change (x ≫ forgetful a (d) ha hd) ≫ prod.snd = e y ↔ _
      rw [rationalForgetful_comp_snd (d := d) ha hd
        had]
      rfl
  exact (Nat.card_congr ef).trans (natCard_yOneLevelFiber_of_markingCount ha had count (e y))

/-- The actual rational forgetful morphism has exactly `3 * 4 ^ n` points in every geometric
fibre of its open target. -/
theorem natCard_rationalForgetfulDyadicFiber [IsSepClosed F] (n : ℕ)
    (y : Spec (.of F) ⟶ rationalYOne 37) :
    Nat.card {x : Spec (.of F) ⟶ rationalYOne (37 * 2 ^ (n + 1)) //
      x ≫ forgetful 37 (2 ^ (n + 1)) (by decide) (by positivity) = y} = 3 * 4 ^ n := by
  apply natCard_rationalForgetfulFiber_of_markingCount _ _ (four_le_dyadicLevel n)
  intro W _ P hP
  exact natCard_geometricMarkingLifts W n (Nat.cast_ne_zero.mpr (by positivity)) hP

#print axioms rationalForgetful_comp_snd
#print axioms natCard_rationalForgetfulDyadicFiber

end
end GonalitySectionFive
