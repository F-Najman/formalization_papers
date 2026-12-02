import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import RationalYOneCompactification
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# The forgetful morphism on the rational modular opens

For `M ≥ 4` and `d > 0`, the map from `Y₁(Md)` to `Y₁(M)` classifies the universal
elliptic curve with its marking multiplied by `d`. The same construction over a base
scheme supplies the compatibility with pullback of marked elliptic curves.
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti.AlgebraicGeometry SporadicIsogenyDescent

namespace SectionFiveForgetfulOpen

noncomputable section

universe u

open EllipticCurveGeom

private theorem exactOrder_pow {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {M d : ℕ}
    (hd : 0 < d) (hP : E.IsOfNaiveExactOrder P (M * d)) :
    E.IsOfNaiveExactOrder (P ^ d) M := by
  refine ⟨?_, fun k hk hkM ↦ ?_⟩
  · rw [← pow_mul, Nat.mul_comm d M, hP.pow_eq_one]
  · rw [isEmpty_equalizer_congr ((pow_mul P d k).symm.trans
      (congrArg (fun n : ℕ ↦ P ^ n) (Nat.mul_comm d k))) rfl]
    exact hP.isEmpty_equalizer (Nat.mul_dvd_mul_right hk d)
      (fun heq ↦ hkM (Nat.eq_of_mul_eq_mul_right hd heq))

section Based

variable {B : Scheme.{u}} {M d : ℕ} [NeZero M] [NeZero (M * d)]

private theorem existsUnique_forgetfulFamily (hM : 4 ≤ M) (hd : 0 < d) :
    ∃! k : EllObj.yOne B (M * d) ⟶ EllObj.yOne B M,
      pointsPullback k.isPullback k.zero_total EllObj.yOnePoint = EllObj.yOnePoint ^ d := by
  have h := EllObj.existsUnique_hom_yOne (B := B) hM
    (exactOrder_pow hd (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := M * d)))
  refine (existsUnique_congr ?_).mp h
  intro k
  rw [pointsPullback_comp (EllObj.yOneι B M).isPullback (EllObj.yOneι B M).zero_total
    k.isPullback k.zero_total]
  rfl

/-- The cartesian morphism of universal elliptic curves classifying the multiple of the marking. -/
def forgetfulFamily (hM : 4 ≤ M) (hd : 0 < d) :
    EllObj.yOne B (M * d) ⟶ EllObj.yOne B M :=
  (existsUnique_forgetfulFamily (B := B) hM hd).exists.choose

/-- The target marking pulls back to `d` times the source marking. -/
theorem forgetfulFamily_marking (hM : 4 ≤ M) (hd : 0 < d) :
    pointsPullback (forgetfulFamily (B := B) hM hd).isPullback
      (forgetfulFamily (B := B) hM hd).zero_total EllObj.yOnePoint = EllObj.yOnePoint ^ d :=
  (existsUnique_forgetfulFamily (B := B) hM hd).exists.choose_spec

/-- On every marked family, composing with the forgetful map multiplies its marking by `d`. -/
theorem forgetfulFamily_comp_marking (hM : 4 ≤ M) (hd : 0 < d) {X : EllObj B}
    (f : X ⟶ EllObj.yOne B (M * d)) :
    pointsPullback (f ≫ forgetfulFamily hM hd).isPullback
      (f ≫ forgetfulFamily hM hd).zero_total EllObj.yOnePoint =
      (pointsPullback f.isPullback f.zero_total EllObj.yOnePoint) ^ d := by
  let k := forgetfulFamily (B := B) hM hd
  rw [pointsPullback_comp k.isPullback k.zero_total f.isPullback f.zero_total,
    forgetfulFamily_marking hM hd, map_pow]

end Based

open NajmanSupersingular.YOneModel (forgetBase_comp productIso)

/-- The forgetful morphism on the rational models used in the paper. -/
def forgetful (M d : ℕ) (hM : 4 ≤ M) (hd : 0 < d) :
    rationalYOne (M * d) ⟶ rationalYOne M := by
  have : NeZero M := ⟨by omega⟩
  have : NeZero (M * d) := ⟨Nat.mul_ne_zero (NeZero.ne M) hd.ne'⟩
  exact (productIso (M * d) (Spec (.of ℚ))).inv ≫
    (forgetfulFamily (B := Spec (.of ℚ)) hM hd).base ≫ (productIso M (Spec (.of ℚ))).hom

/-- The rational forgetful morphism lies over `Spec ℚ`. -/
@[reassoc]
theorem forgetful_over (M d : ℕ) (hM : 4 ≤ M) (hd : 0 < d) :
    forgetful M d hM hd ≫ (prod.fst : rationalYOne M ⟶ Spec (.of ℚ)) = prod.fst := by
  have : NeZero M := ⟨by omega⟩
  have : NeZero (M * d) := ⟨Nat.mul_ne_zero (NeZero.ne M) hd.ne'⟩
  let B := Spec (.of ℚ)
  have h (N : ℕ) [NeZero N] : (productIso N B).hom ≫ prod.fst =
      (EllObj.yOne B N).structureMap := prod.lift_fst _ _
  rw [forgetful, Category.assoc, Category.assoc, h, EllObj.Hom.base_structureMap, ← h,
    Iso.inv_hom_id_assoc]

private theorem productIso_rationalYOneJ (N : ℕ) [NeZero N] :
    ((productIso N (Spec (.of ℚ))).hom).appTop (rationalYOneJ N) =
      (EllObj.yOne (Spec (.of ℚ)) N).curve.j := by
  let B := Spec (.of ℚ)
  let i := EllObj.yOneι B N
  have hb : (productIso N B).hom ≫ (prod.snd ≫ UniversalTate.yOneι N) =
      i.base ≫ prod.snd := by
    rw [← Category.assoc]
    change (prod.lift _ _ ≫ prod.snd) ≫ UniversalTate.yOneι N = _
    rw [prod.lift_snd, forgetBase_comp]
  rw [rationalYOneJ, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hb]
  exact appTop_j_of_isPullback (i.isPullback.paste_horiz
    (EllObj.isPullback_prodCurveProj B UniversalTate.curveGeom))
    (by rw [EllObj.Hom.zero_total_assoc, EllObj.zero_prodCurveProj, Category.assoc])

/-- Forgetting part of the level structure preserves the universal `j`-coordinate. -/
theorem forgetful_preserves_j (M d : ℕ) (hM : 4 ≤ M) (hd : 0 < d) :
    (forgetful M d hM hd).appTop (rationalYOneJ M) = rationalYOneJ (M * d) := by
  have : NeZero M := ⟨by omega⟩
  have : NeZero (M * d) := ⟨Nat.mul_ne_zero (NeZero.ne M) hd.ne'⟩
  let B := Spec (.of ℚ)
  let k := forgetfulFamily (B := B) hM hd
  let e := productIso (M * d) B
  have he : Function.LeftInverse e.inv.appTop e.hom.appTop := by
    intro x
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
  apply he.injective
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  change (e.hom ≫ e.inv ≫ k.base ≫ (productIso M B).hom).appTop _ = _
  rw [Iso.hom_inv_id_assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    productIso_rationalYOneJ, appTop_j_of_isPullback k.isPullback k.zero_total]
  exact (productIso_rationalYOneJ (M * d)).symm

private theorem exists_rationalYOneJValue {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (N : ℕ) (hN : 4 ≤ N) (j : K) :
    ∃ f : Spec (.of K) ⟶ rationalYOne N, rationalYOneJValue f = j := by
  classical
  have : NeZero N := ⟨by omega⟩
  let B := Spec (.of ℚ)
  let W := WeierstrassCurve.ofJ j
  let X : EllObj B := ⟨Spec (.of K), Spec.map (CommRingCat.ofHom (algebraMap ℚ K)),
    W.toEllipticCurveGeom⟩
  obtain ⟨P, hP⟩ := W.toEllipticCurveGeom.exists_isOfNaiveExactOrder
    (N := N) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  obtain ⟨k, -⟩ := (EllObj.existsUnique_hom_yOne (X := X) hN hP).exists
  refine ⟨k.base ≫ (productIso N B).hom, ?_⟩
  rw [rationalYOneJValue, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    productIso_rationalYOneJ, appTop_j_of_isPullback k.isPullback k.zero_total]
  change (Scheme.ΓSpecIso (.of K)).hom W.toEllipticCurveGeom.j = j
  rw [W.j_toEllipticCurveGeom, ← CommRingCat.comp_apply, Iso.inv_hom_id,
    CommRingCat.id_apply, WeierstrassCurve.ofJ_j]

/-- The rational forgetful morphism between integral modular opens is dominant. -/
theorem forgetful_isDominant (M d : ℕ) (hM : 4 ≤ M) (hd : 0 < d)
    [IsIntegral (rationalYOne (M * d))] [IsIntegral (rationalYOne M)] :
    IsDominant (forgetful M d hM hd) := by
  let f := forgetful M d hM hd
  refine isDominant_iff_genericPoint_eq.mpr ?_
  by_contra hn
  have := RationalYOneCompactification.smoothDimension_rationalYOne M hM
  have hdim : topologicalKrullDim (rationalYOne M) ≤ 1 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (RationalYOneCompactification.rationalStructureMap M)).le
  have hc := Scheme.isClosed_singleton_of_ne_genericPoint hdim hn
  have hconst (x : rationalYOne (M * d)) : f x = f (genericPoint _) :=
    ((genericPoint_specializes x).map f.continuous).mem_closed hc rfl
  let K := AlgebraicClosure ℚ
  have hMd : 4 ≤ M * d := hM.trans (Nat.le_mul_of_pos_right _ hd)
  obtain ⟨z, hz⟩ := exists_rationalYOneJValue (K := K) (M * d) hMd 0
  obtain ⟨w, hw⟩ := exists_rationalYOneJValue (K := K) (M * d) hMd 1728
  let p := IsLocalRing.closedPoint (CommRingCat.of K)
  have hvalue (g : Spec (.of K) ⟶ rationalYOne (M * d)) :
      rationalYOneJValue (g ≫ f) = rationalYOneJValue g := by
    rw [rationalYOneJValue, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      forgetful_preserves_j]
    rfl
  have heq : (w ≫ f) p = (z ≫ f) p := (hconst (w p)).trans (hconst (z p)).symm
  have hzero := (rationalYOneJValue_eq_residueField (z ≫ f) p).trans
    ((hvalue z).trans hz)
  have hres : rationalYOneJAt ((z ≫ f) p) = 0 := by
    apply ((z ≫ f).residueFieldMap p ≫ (Scheme.Spec.residueFieldIsoOfField p).hom).hom.injective
    rw [map_zero]
    exact hzero
  have hnonzero := (rationalYOneJValue_eq_residueField (w ≫ f) p).trans
    ((hvalue w).trans hw)
  have hres' : rationalYOneJAt ((w ≫ f) p) = 0 := by rw [heq, hres]
  change ((w ≫ f).residueFieldMap p ≫ (Scheme.Spec.residueFieldIsoOfField p).hom).hom
    (rationalYOneJAt ((w ≫ f) p)) = _ at hnonzero
  rw [hres', map_zero] at hnonzero
  exact (by norm_num : (0 : K) ≠ 1728) hnonzero

#print axioms forgetful
#print axioms forgetfulFamily_comp_marking
#print axioms forgetful_isDominant

end

end SectionFiveForgetfulOpen
