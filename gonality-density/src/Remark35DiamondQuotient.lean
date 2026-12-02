import Remark35RationalTower
import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.Galois.FixedField
import Mathlib.Data.ZMod.QuotientGroup

/-! The rational fixed field of the level-25 diamond operator and its rational place. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom
open NajmanSupersingular NajmanSupersingular.YOneModel
open RationalYOneCompactification SectionFive SectionFive.GoodPrime SporadicIsogenyDescent
open WeierstrassCurve WeierstrassCurve.UniversalTate
open scoped MatrixGroups IntermediateField

namespace Remark35DiamondQuotient
noncomputable section

private theorem level25 : 4 ≤ (25 : ℕ) := by decide
local instance : NeZero (25 : ℕ) := ⟨by decide⟩

private abbrev B := Spec (.of ℚ)
private abbrev A := EllObj.yOne B 25
private abbrev X := A.base
private abbrev c := curve 25 level25

private local instance : IsIntegral (rationalYOne 25) := SectionFive.rationalOpenIntegral 25 level25
private local instance : IsIntegral X := IsIntegral.of_isIso (productIso 25 B).inv
private local instance : X.Over B := ⟨A.structureMap⟩

/-- The rational function field of X₁(25). -/
abbrev F := c.functionField

private abbrev d : A ≅ A := diamondFamilyIso B level25 6 (by decide)

private def baseIso (e : A ≅ A) : X ≅ X where
  hom := e.hom.base
  inv := e.inv.base
  hom_inv_id := congrArg (fun g : A ⟶ A ↦ g.base) e.hom_inv_id
  inv_hom_id := congrArg (fun g : A ⟶ A ↦ g.base) e.inv_hom_id

private def action (e : A ≅ A) : X.functionField ≃ₐ[ℚ] X.functionField :=
  let _ : (baseIso e).hom.IsOver B := ⟨e.hom.base_structureMap⟩
  AlgEquiv.ofRingEquiv (f := (baseIso e).hom.functionFieldEquiv)
    ((baseIso e).hom.functionFieldMap_algebraMap ℚ)

private def iter : ℕ → (A ≅ A)
  | 0 => Iso.refl A
  | n + 1 => iter n ≪≫ d

private theorem pullback_iter (n : ℕ) :
    pullbackMarked B (iter n).hom = EllObj.yOnePoint (B := B) (N := 25) ^ ((6 : ℕ)^n) := by
  induction n with
  | zero =>
    simp only [iter, pow_zero, pow_one, Iso.refl_hom]
    exact pointsPullback_id _
  | succ n ih =>
    rw [iter, Iso.trans_hom, pullbackMarked_comp_diamondFamily, ih, ← pow_mul, ← pow_succ]

private theorem equal_of_pullback_mark (f g : A ⟶ A)
    (h : pullbackMarked B f = pullbackMarked B g) : f = g := by
  let i := EllObj.yOneι B 25
  have hc (e : A ⟶ A) : pullbackMarked B e = pointsPullback (e ≫ i).isPullback
      (e ≫ i).zero_total (EllObj.universalTatePoint B) :=
    (pointsPullback_comp _ _ _ _ _).symm
  have hp : A.curve.IsOfNaiveExactOrder (pullbackMarked B f) 25 :=
    EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback f.isPullback f.zero_total
  obtain ⟨l, _, huniq⟩ := EllObj.existsUnique_hom_yOne level25 hp
  exact (huniq f (hc f).symm).trans (huniq g ((hc g).symm.trans h.symm)).symm

private theorem iter_five_hom :
    (iter 5).hom = 𝟙 A := by
  apply equal_of_pullback_mark
  rw [pullback_iter, pow_eq_pow_of_modEq
    (show (6 : ℕ)^5 ≡ 1 [MOD 25] by decide)
    EllObj.isOfNaiveExactOrder_yOnePoint.pow_eq_one, pow_one]
  exact (pointsPullback_id _).symm

private theorem action_iter (n : ℕ) : action (iter n) = action d ^ n := by
  induction n with
  | zero =>
    ext x
    change (𝟙 X : X ⟶ X).functionFieldMap x = x
    rw [Scheme.Hom.functionFieldMap_id]
    rfl
  | succ n ih =>
    rw [pow_succ, ← ih]
    ext x
    change ((iter n).hom.base ≫ d.hom.base).functionFieldMap x =
      (iter n).hom.base.functionFieldMap (d.hom.base.functionFieldMap x)
    rw [Scheme.Hom.functionFieldMap_comp]
    rfl

private abbrev incl : X ⟶ c := (productIso 25 B).hom ≫ inclusion 25 level25

private def openFieldEquiv : F ≃ₐ[ℚ] X.functionField := by
  let i := incl
  let : i.IsOver B := ⟨by
    change ((productIso 25 B).hom ≫ inclusion 25 level25) ≫ (c ↘ B) = A.structureMap
    rw [Category.assoc, openToNormalizedCurve_comp]
    exact prod.lift_fst _ _⟩
  exact AlgEquiv.ofRingEquiv (f := i.functionFieldEquiv) (i.functionFieldMap_algebraMap ℚ)

/-- Pullback by the diamond operator corresponding to a unit modulo 25. -/
def diamondPullback (m : ℕ) (hm : m.Coprime 25) : F ≃ₐ[ℚ] F :=
  openFieldEquiv.symm.autCongr (action (diamondFamilyIso B level25 m hm))

/-- Pullback by the diamond operator taking the marking to six times itself. -/
abbrev diamond6 : F ≃ₐ[ℚ] F := diamondPullback 6 (by decide)

/-- The diamond operator acting on the fine rational open in its product presentation. -/
def openDiamond6 : rationalYOne 25 ≅ rationalYOne 25 :=
  (productIso 25 B).symm ≪≫ baseIso d ≪≫ productIso 25 B

private abbrev genericX := X.fromSpecStalk (genericPoint X)
private abbrev genericC := c.fromSpecStalk (genericPoint c)

/-- Field pullback intertwines an automorphism of the field of a generically classifying point
with the actual rational diamond operator. -/
theorem intertwines_of_generic_classifyingPoint {K : Type} [Field K] [Algebra ℚ K]
    (φ : F →ₐ[ℚ] K) (σ : K ≃ₐ[ℚ] K) (f : Spec (.of K) ⟶ rationalYOne 25)
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ genericC =
      f ≫ inclusion 25 level25)
    (hσ : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ f = f ≫ openDiamond6.hom) :
    σ.toAlgHom.comp φ = φ.comp diamond6.toAlgHom := by
  let e := productIso 25 B
  let r := f ≫ e.inv
  let ψ := φ.comp openFieldEquiv.symm.toAlgHom
  have hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ genericX = r := by
    apply (cancel_mono incl).mp
    rw [Category.assoc, ← incl.SpecMap_functionFieldMap_fromSpecStalk,
      ← Spec.map_comp_assoc]
    have hcomp : incl.functionFieldMap ≫ CommRingCat.ofHom ψ.toRingHom =
        CommRingCat.ofHom φ.toRingHom := by
      ext a
      change φ (openFieldEquiv.symm (openFieldEquiv a)) = φ a
      rw [AlgEquiv.symm_apply_apply]
    calc
      _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ genericC :=
        congrArg (fun g : F ⟶ CommRingCat.of K ↦ Spec.map g ≫ genericC) hcomp
      _ = f ≫ inclusion 25 level25 := hφ
      _ = _ := by simp only [incl, r, e, Category.assoc, Iso.inv_hom_id_assoc]
  have hr : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r = r ≫ (baseIso d).hom := by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ f ≫ e.inv =
      (f ≫ e.inv) ≫ (baseIso d).hom
    rw [← Category.assoc, hσ]
    simp only [openDiamond6, Iso.trans_hom, Iso.symm_hom, e, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hx : σ.toAlgHom.comp ψ = ψ.comp (action d).toAlgHom := by
    apply AlgHom.toRingHom_injective
    change (CommRingCat.ofHom (σ.toRingHom.comp ψ.toRingHom)).hom =
      (CommRingCat.ofHom (ψ.toRingHom.comp (action d).toRingHom)).hom
    rw [← CommRingCat.hom_ext_iff, ← Spec.map_inj, ← cancel_mono genericX]
    change Spec.map (CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom σ.toRingHom) ≫ genericX =
      Spec.map ((baseIso d).hom.functionFieldMap ≫ CommRingCat.ofHom ψ.toRingHom) ≫ genericX
    have hd : Spec.map (baseIso d).hom.functionFieldMap ≫ genericX =
        genericX ≫ (baseIso d).hom :=
      (baseIso d).hom.SpecMap_functionFieldMap_fromSpecStalk
    calc
      _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r := by
        rw [Spec.map_comp_assoc, hψ]
      _ = r ≫ (baseIso d).hom := hr
      _ = _ := by
        rw [← hψ, Category.assoc, ← hd, ← Category.assoc, ← Spec.map_comp]
        rfl
  ext a
  have h := AlgHom.congr_fun hx (openFieldEquiv a)
  change σ (φ (openFieldEquiv.symm (openFieldEquiv a))) =
    φ (openFieldEquiv.symm (action d (openFieldEquiv a))) at h
  change σ (φ a) = φ (openFieldEquiv.symm (action d (openFieldEquiv a)))
  simpa only [AlgEquiv.symm_apply_apply] using h

private abbrev curveOverQ {K : Type} [Field K] [Algebra ℚ K]
    (W : WeierstrassCurve K) [W.IsElliptic] : EllObj B :=
  ⟨Spec (.of K), Spec.map (CommRingCat.ofHom (algebraMap ℚ K)), W.toEllipticCurveGeom⟩

private theorem classifyingCoords {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
    {W : WeierstrassCurve K} [W.IsElliptic] (P : W.toAffine.Point) (hP : addOrderOf P = 25)
    (f : curveOverQ W ⟶ A) (hf : pullbackMarked B f = geomPoint K W P) :
    (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv K 25
      (f.base ≫ forgetBase 25 B)).val =
      (⟨W, P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs := by
  have h := geomPoint_exactOrder 25 K hP
  obtain ⟨g, hg, _⟩ := EllObj.existsUnique_hom_yOne (B := baseField K)
    (X := curveFamily K W) level25 h
  let i := EllObj.yOneι (baseField K) 25
  let g' := g ≫ i
  have hm : pullbackMarked (baseField K) g = geomPoint K W P :=
    (pointsPullback_comp _ _ _ _ _).symm.trans hg
  let fg := EllObj.homProdCurveEquiv (curveFamily K W) g'
  have hcoords : fg.val.1 = (g.base ≫ forgetBase 25 (baseField K)) ≫ TauCeti.AlgebraicGeometry.UniversalTate.yOneι 25 := by
    rw [EllObj.homProdCurveEquiv_apply_fst, Category.assoc, forgetBase_comp, ← Category.assoc]
    rfl
  have he : f.base ≫ forgetBase 25 B = g.base ≫ forgetBase 25 (baseField K) := by
    apply forgetBase_eq_of_classifying 25 level25 f _ fg.val.2
    · exact hcoords ▸ fg.property.1
    · exact hcoords ▸ fg.property.2
    · have hmarked : pullbackMarked (baseField K) g =
          pointsPullback g'.isPullback g'.zero_total (EllObj.universalTatePoint (baseField K)) :=
        (pointsPullback_comp _ _ _ _ _).symm
      have hh := (EllObj.pointsPullback_prodCurvePoint_eq_iff g' TauCeti.AlgebraicGeometry.UniversalTate.pointHom
        (pullbackMarked (baseField K) g)).mp hmarked.symm
      rw [hf, ← hm, ← hcoords]
      exact hh
  rw [he]
  exact classifiedTateCoefficients 25 K level25 P hP g hm

/-- On a field-valued point, the rational diamond operation replaces P by 6P in the
Tate-normal-form classification. -/
theorem classifyingPoint_mul6 {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
    {W : WeierstrassCurve K} [W.IsElliptic] (P : W.toAffine.Point)
    (hP : addOrderOf P = 25) (hP6 : addOrderOf (6 • P) = 25)
    (f : Spec (.of K) ⟶ rationalYOne 25)
    (hf : f ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap ℚ K)))
    (hcoeff : (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv K 25
      (f ≫ prod.snd)).val = (⟨W, P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs) :
    (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv K 25
      ((f ≫ openDiamond6.hom) ≫ prod.snd)).val =
      (⟨W, 6 • P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs := by
  have h := geomPoint_exactOrder 25 K hP
  obtain ⟨g, hg, _⟩ := EllObj.existsUnique_hom_yOne (B := B) (X := curveOverQ W) level25 h
  have hm : pullbackMarked B g = geomPoint K W P :=
    (pointsPullback_comp _ _ _ _ _).symm.trans hg
  let e := productIso 25 B
  have he : g.base ≫ e.hom = f := by
    apply prod.hom_ext
    · rw [Category.assoc, productIso_hom_fst, g.base_structureMap]
      exact hf.symm
    · rw [Category.assoc, productIso_hom_snd]
      apply (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv K 25).injective
      exact Subtype.ext ((classifyingCoords P hP g hm).trans hcoeff.symm)
  have ho : pullbackMarked B (g ≫ d.hom) = geomPoint K W (6 • P) := by
    rw [pullbackMarked_comp_diamondFamily, hm, geomPoint, geomPoint, ofAdd_nsmul, map_pow]
  rw [← he]
  change ((TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv K 25)
    ((((g.base ≫ e.hom) ≫ openDiamond6.hom) ≫ prod.snd))).val = _
  simp only [openDiamond6, Iso.trans_hom, Iso.symm_hom, e, Category.assoc,
    Iso.hom_inv_id_assoc, productIso_hom_snd]
  exact classifyingCoords (6 • P) hP6 (g ≫ d.hom) ho

theorem openDiamond6_over :
    openDiamond6.hom ≫ (prod.fst : rationalYOne 25 ⟶ B) = prod.fst := by
  simp only [openDiamond6, Iso.trans_hom, Iso.symm_hom, Category.assoc, productIso_hom_fst]
  change (productIso 25 B).inv ≫ d.hom.base ≫ A.structureMap = prod.fst
  rw [d.hom.base_structureMap]
  calc
    (productIso 25 B).inv ≫ A.structureMap =
        (productIso 25 B).inv ≫ (productIso 25 B).hom ≫ prod.fst :=
      congrArg ((productIso 25 B).inv ≫ ·) (productIso_hom_fst 25 ℚ).symm
    _ = _ := Iso.inv_hom_id_assoc _ _

/-- Equality of the two Tate coordinates after a field automorphism proves the
classifying-point square for the diamond operator. -/
theorem classifyingPoint_square_of_tateCoeffs {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
    (σ : K ≃ₐ[ℚ] K) {W : WeierstrassCurve K} [W.IsElliptic] (P : W.toAffine.Point)
    (hP : addOrderOf P = 25) (hP6 : addOrderOf (6 • P) = 25)
    (f : Spec (.of K) ⟶ rationalYOne 25)
    (hf : f ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap ℚ K)))
    (hcoeff : (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv K 25
      (f ≫ prod.snd)).val = (⟨W, P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs)
    (hσ : let ab := (⟨W, P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs
          (σ ab.1, σ ab.2) = (⟨W, 6 • P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ f = f ≫ openDiamond6.hom := by
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, openDiamond6_over, hf, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 1
    ext x
    exact σ.commutes x
  · apply (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv K 25).injective
    apply Subtype.ext
    rw [classifyingPoint_mul6 P hP hP6 f hf hcoeff]
    have he (z : Spec (.of K) ⟶ TauCeti.AlgebraicGeometry.UniversalTate.yOne 25) :
        (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv K 25
          (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z)).val =
        let ab := (TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv K 25 z).val
        (σ ab.1, σ ab.2) := by
      simp [TauCeti.AlgebraicGeometry.UniversalTate.coe_yOnePointsEquiv_apply, Category.assoc]
    rw [Category.assoc, he, hcoeff]
    exact hσ

theorem diamond6_pow_five : diamond6 ^ 5 = 1 := by
  unfold diamond6 diamondPullback
  rw [← map_pow, ← action_iter]
  have h : action (iter 5) = 1 := by
    have he : iter 5 = Iso.refl _ := Iso.ext iter_five_hom
    rw [he]
    ext x
    change (𝟙 X : X ⟶ X).functionFieldMap x = x
    rw [Scheme.Hom.functionFieldMap_id]
    rfl
  rw [h, map_one]

/-- The fixed field of the subgroup generated by the diamond pullback attached to six. -/
def DiamondField : IntermediateField ℚ F := IntermediateField.fixedField (Subgroup.zpowers diamond6)

local instance : Algebra ℚ DiamondField := DiamondField.algebra'

private def negation : A ⟶ A where
  base := 𝟙 _
  base_structureMap := Category.id_comp _
  total := A.curve.neg
  isPullback := IsPullback.of_horiz_isIso ⟨by simp⟩
  zero_total := by simp

private abbrev mark := EllObj.yOnePoint (B := B) (N := 25)

private theorem pullback_negation : pullbackMarked B negation = mark⁻¹ := by
  symm
  apply (eq_pointsPullback_iff _ _).mpr
  change (mark⁻¹).left ≫ A.curve.neg = 𝟙 X ≫ mark.left
  rw [← hom_inv_left, inv_inv, Category.id_comp]

private theorem mark_pow_24 : mark ^ (24 : ℕ) = mark⁻¹ := by
  have hh : mark ^ (25 : ℕ) = 1 := EllObj.isOfNaiveExactOrder_yOnePoint.pow_eq_one
  calc
    _ = mark ^ (24 : ℕ) * (mark * mark⁻¹) := by simp
    _ = _ := by rw [← _root_.mul_assoc, ← pow_succ, show 24 + 1 = (25 : ℕ) by decide, hh, _root_.one_mul]

private theorem pullback_iter_negation (k : ℕ) :
    pullbackMarked B ((iter k).hom ≫ negation) = mark ^ (24 * (6 : ℕ)^k) := by
  have he : pullbackMarked B ((iter k).hom ≫ negation) =
      pointsPullback (iter k).hom.isPullback (iter k).hom.zero_total
        (pullbackMarked B negation) := pointsPullback_comp _ _ _ _ _
  rw [he, pullback_negation, ← mark_pow_24, map_pow, ←
    show pullbackMarked B (iter k).hom =
      pointsPullback (iter k).hom.isPullback (iter k).hom.zero_total mark from rfl,
    pullback_iter, ← pow_mul, Nat.mul_comm]

private theorem action_eq_of_base_eq {e e' : A ≅ A} (h : e.hom.base = e'.hom.base) :
    action e = action e' := by
  have he : baseIso e = baseIso e' := Iso.ext h
  ext x
  exact congrArg (fun a : X ≅ X ↦ a.hom.functionFieldEquiv x) he

private theorem diamond_eq_power_of_modEq (m : ℕ) (hm : m.Coprime 25) (k : ℕ)
    (h : m ≡ (6 : ℕ)^k [MOD 25] ∨ m ≡ 24 * (6 : ℕ)^k [MOD 25]) :
    diamondPullback m hm = diamond6 ^ k := by
  let e := diamondFamilyIso B level25 m hm
  have hbase : e.hom.base = (iter k).hom.base := by
    rcases h with hp | hp
    · have he : e.hom = (iter k).hom := by
        apply equal_of_pullback_mark
        change pullbackMarked B (diamondFamily B level25 m hm) = _
        rw [pullbackMarked_diamondFamily, pullback_iter,
          pow_eq_pow_of_modEq hp EllObj.isOfNaiveExactOrder_yOnePoint.pow_eq_one]
      exact congrArg (fun f : A ⟶ A ↦ f.base) he
    · have he : e.hom = (iter k).hom ≫ negation := by
        apply equal_of_pullback_mark
        change pullbackMarked B (diamondFamily B level25 m hm) = _
        rw [pullbackMarked_diamondFamily, pullback_iter_negation,
          pow_eq_pow_of_modEq hp EllObj.isOfNaiveExactOrder_yOnePoint.pow_eq_one]
      exact (congrArg (fun f : A ⟶ A ↦ f.base) he).trans (Category.comp_id _)
  change openFieldEquiv.symm.autCongr (action e) = _
  rw [action_eq_of_base_eq hbase, action_iter]
  exact map_pow _ _ _

private theorem mod25_generator (m : ℕ) (hm : m % 5 = 1 ∨ m % 5 = 4) :
    ∃ k < 5, m ≡ (6 : ℕ)^k [MOD 25] ∨ m ≡ 24 * (6 : ℕ)^k [MOD 25] := by
  have hfinite : ∀ a : Fin 25, a.val % 5 = 1 ∨ a.val % 5 = 4 →
      ∃ k : Fin 5, a.val ≡ (6 : ℕ)^k.val [MOD 25] ∨
        a.val ≡ 24 * (6 : ℕ)^k.val [MOD 25] := by decide
  let a : Fin 25 := ⟨m % 25, Nat.mod_lt _ (by decide)⟩
  have ha : a.val % 5 = 1 ∨ a.val % 5 = 4 := by
    simpa [a, Nat.mod_mod_of_dvd _ (show 5 ∣ 25 by decide)] using hm
  obtain ⟨k, hk⟩ := hfinite a ha
  have hz : m ≡ a.val [MOD 25] := (Nat.mod_modEq _ _).symm
  exact ⟨k.val, k.isLt, hk.imp (hz.trans ·) (hz.trans ·)⟩

/-- The fixed field of ⟨6⟩ is precisely the field invariant under every diamond whose
label is congruent to either sign modulo five. -/
theorem mem_DiamondField_iff (x : F) :
    x ∈ DiamondField ↔ ∀ (m : ℕ) (hm : m.Coprime 25),
      m % 5 = 1 ∨ m % 5 = 4 → diamondPullback m hm x = x := by
  constructor
  · intro hx m hm hs
    obtain ⟨k, _, hk⟩ := mod25_generator m hs
    rw [diamond_eq_power_of_modEq m hm k hk]
    exact ((IntermediateField.mem_fixedField_iff (Subgroup.zpowers diamond6) x).mp hx) _ (Subgroup.npow_mem_zpowers _ _)
  · intro h
    exact (IntermediateField.mem_fixedField_zpowers_iff _ _).mpr (h 6 (by decide) (by decide))

private theorem diamondGroup_card_pos : 0 < Nat.card (Subgroup.zpowers diamond6) := by
  rw [Nat.card_zpowers]
  have h := orderOf_dvd_iff_pow_eq_one.mpr diamond6_pow_five
  by_contra! h'
  rw [Nat.eq_zero_of_le_zero h'] at h
  omega

private instance : Finite (Subgroup.zpowers diamond6) :=
  Nat.finite_of_card_ne_zero diamondGroup_card_pos.ne'

/-- The degree of the fixed field divides five. -/
theorem degree_dvd_five : Module.finrank DiamondField F ∣ 5 := by
  classical
  let : Fintype (Subgroup.zpowers diamond6) := Fintype.ofFinite _
  rw [show Module.finrank DiamondField F = Fintype.card (Subgroup.zpowers diamond6) from
    FixedPoints.finrank_eq_card (Subgroup.zpowers diamond6) F, ← Nat.card_eq_fintype_card,
    Nat.card_zpowers, orderOf_dvd_iff_pow_eq_one]
  exact diamond6_pow_five

private instance : FiniteDimensional DiamondField F := by
  apply Module.finite_of_finrank_pos
  classical
  let : Fintype (Subgroup.zpowers diamond6) := Fintype.ofFinite _
  rw [show Module.finrank DiamondField F = Fintype.card (Subgroup.zpowers diamond6) from
    FixedPoints.finrank_eq_card (Subgroup.zpowers diamond6) F, ← Nat.card_eq_fintype_card]
  exact diamondGroup_card_pos

private theorem isFunctionField_fixed : IsFunctionField ℚ DiamondField :=
  (Scheme.IsCurveOver.isFunctionField (k := ℚ) (X := c)).of_isAlgebraic_top

/-- The rational section of X₁(25) restricts to a degree-one place of the fixed field. -/
theorem exists_degree_one_place : ∃ P : Place ℚ DiamondField, P.degree = 1 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let hp : ¬ 2 ∣ 25 := by decide
  obtain ⟨e, _, he⟩ := exists_curveIso 25 2 hp level25
  obtain ⟨s, hs⟩ := exists_generic_section 25 2 hp level25
  let t := s ≫ e.inv
  have ht : t ≫ (c ↘ B) = 𝟙 B := by
    dsimp only [t]
    rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, hs]
  let x := t (IsLocalRing.closedPoint ℚ)
  have hc : Order.coheight x = 1 := Scheme.IsCurveOver.coheight_section_eq_one ℚ ht
  let : IsDiscreteValuationRing (c.presheaf.stalk x) :=
    isDiscreteValuationRing_stalk_of_smooth ℚ ⟨x, hc⟩
  let P : Place ℚ F := c.toPlace x
  have hP : P.degree = 1 :=
    (Scheme.toPlace_degree_eq_residueDegree c x).trans
      (residueDegree_eq_one_of_section ht _)
  let Q : Place ℚ DiamondField := P.restrict ℚ DiamondField
  refine ⟨Q, le_antisymm ?_ (Q.one_le_degree_of_isFunctionField isFunctionField_fixed)⟩
  rw [← hP]
  exact P.degree_restrict_le ℚ DiamondField

/-- Genus zero suffices for rationality of the actual fixed field, since the rational
place is supplied by the Laurent Tate family. -/
theorem rational_of_genus_zero (h : genus ℚ DiamondField = 0) :
    letI : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
    Nonempty (DiamondField ≃ₐ[ℚ] RatFunc ℚ) := by
  obtain ⟨P, hP⟩ := exists_degree_one_place
  exact nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one
    isFunctionField_fixed h ⟨WeilDivisor.ofPoint P, by rw [Divisor.degree_ofPoint, hP]; norm_num⟩

section Rationality

local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- An equivariant embedding into a field with rational cyclic invariants proves rationality
of the modular diamond fixed field. -/
theorem rational_of_intertwines {K : Type} [Field K] [Algebra ℚ K]
    (φ : F →ₐ[ℚ] K) (σ : K ≃ₐ[ℚ] K)
    (h : σ.toAlgHom.comp φ = φ.comp diamond6.toAlgHom)
    (e : let L := IntermediateField.fixedField (Subgroup.zpowers σ)
         letI : Algebra ℚ L := L.algebra'
         L ≃ₐ[ℚ] RatFunc ℚ) :
    Nonempty (DiamondField ≃ₐ[ℚ] RatFunc ℚ) := by
  let L := IntermediateField.fixedField (Subgroup.zpowers σ)
  let : Algebra ℚ L := L.algebra'
  let ψ : DiamondField →ₐ[ℚ] L :=
    (φ.comp DiamondField.val).codRestrict L.toSubalgebra (fun x ↦ by
      change φ x ∈ L
      rw [IntermediateField.mem_fixedField_zpowers_iff]
      have hx := (IntermediateField.mem_fixedField_zpowers_iff diamond6 x.val).mp x.property
      exact (AlgHom.congr_fun h x.val).trans (congrArg φ hx))
  exact rational_of_genus_zero (genus_eq_zero_of_algHom_ratFunc (e.toAlgHom.comp ψ))

/-- An equivariant plane model suffices when its fixed rational parameter has degree five
and the model automorphism is nontrivial. -/
theorem rational_of_equivariant_degree_five_model {K : Type} [Field K] [Algebra ℚ K]
    (φ : F →ₐ[ℚ] K) (σ : K ≃ₐ[ℚ] K)
    (h : σ.toAlgHom.comp φ = φ.comp diamond6.toAlgHom)
    (j : RatFunc ℚ →ₐ[ℚ] K) (hdeg : Module.finrank j.fieldRange K = 5)
    (hfix : ∀ x, σ (j x) = j x) (hne : σ ≠ 1) :
    Nonempty (DiamondField ≃ₐ[ℚ] RatFunc ℚ) := by
  let L := IntermediateField.fixedField (Subgroup.zpowers σ)
  let S := j.fieldRange
  let : Algebra ℚ L := L.algebra'
  let : Algebra ℚ S := S.algebra'
  let _ : FiniteDimensional S K := Module.finite_of_finrank_pos (by rw [hdeg]; decide)
  have hle : S ≤ L := by
    rintro x ⟨z, rfl⟩
    exact (IntermediateField.mem_fixedField_zpowers_iff _ _).mpr (hfix z)
  let i : S →ₐ[ℚ] L := IntermediateField.inclusion hle
  let : Algebra S L := i.toRingHom.toAlgebra
  have hc : L.val.comp i = S.val := rfl
  let : IsScalarTower S L K := IsScalarTower.of_algebraMap_eq fun x ↦ (AlgHom.congr_fun hc x).symm
  have hd : Module.finrank L K ∣ 5 :=
    ⟨Module.finrank S L, by
      rw [← hdeg, ← Module.finrank_mul_finrank S L K, Nat.mul_comm]⟩
  have hi : Module.finrank L K = 5 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with hh | hh
    · have hL : L = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp hh
      exfalso
      apply hne
      ext z
      have hz : z ∈ L := hL ▸ IntermediateField.mem_top
      exact (IntermediateField.mem_fixedField_zpowers_iff _ _).mp hz
    · exact hh
  have hL := IntermediateField.eq_of_le_of_finrank_eq' hle (hdeg.trans hi.symm)
  exact rational_of_intertwines φ σ h
    ((IntermediateField.equivOfEq hL.symm).trans j.equivFieldRange.symm)

/-- If the fixed field is rational, the level-25 modular gonality lower bound rules out
a trivial action, so the quotient map has degree exactly five. -/
theorem degree_eq_five_of_rational (h : Nonempty (DiamondField ≃ₐ[ℚ] RatFunc ℚ)) :
    Module.finrank DiamondField F = 5 := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp degree_dvd_five with h1 | h5
  · have htop : DiamondField = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp h1
    obtain ⟨e⟩ := h
    have hs : Function.Surjective DiamondField.val := by
      intro x
      exact ⟨⟨x, htop ▸ IntermediateField.mem_top⟩, rfl⟩
    let ψ := AlgEquiv.ofBijective DiamondField.val ⟨DiamondField.val.injective, hs⟩
    have hg := (ψ.symm.trans e).gonality_eq
    rw [gonality_ratFunc] at hg
    have hl := Remark35RationalTower.five_le_gonality_25
    change 5 ≤ gonality ℚ F at hl
    omega
  · exact h5

end Rationality

#print axioms intertwines_of_generic_classifyingPoint
#print axioms classifyingPoint_mul6
#print axioms classifyingPoint_square_of_tateCoeffs
#print axioms diamond6_pow_five
#print axioms mem_DiamondField_iff
#print axioms degree_dvd_five
#print axioms exists_degree_one_place
#print axioms rational_of_genus_zero
#print axioms rational_of_intertwines
#print axioms rational_of_equivariant_degree_five_model
#print axioms degree_eq_five_of_rational

end
end Remark35DiamondQuotient
