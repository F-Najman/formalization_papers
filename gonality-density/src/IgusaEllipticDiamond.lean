import IgusaAuxiliaryOrdinaryCoarseQuotient
import IgusaPrescribedSameCurve
import IgusaJointActionKernel
import IgusaSchweizer
import IgusaOrdinaryFiber
import Mathlib.Data.Nat.Prime.Factorial

/-! # The elliptic automorphism on the first ordinary Igusa fibre -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve IgusaPrincipalMass IgusaOrdinaryScheme MonoidalCategory MonObj
open IgusaChartAction IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaAuxiliaryOrdinary
open IgusaMarkedTower IgusaTameAction IgusaFullLevelUniversal IgusaAuxiliaryModuli
open IgusaPrescribedPairing NajmanSupersingular IsLocalRing ModuliProblem
open scoped PowerSeries MatrixGroups

namespace IgusaEllipticDiamond

noncomputable section

variable {K : Type} [Field K]

/-- The model `y^2 = x^3 - x` in Legendre form at `-1`. -/
abbrev model (K : Type) [Field K] := legendre (-1 : K)

theorem model_isElliptic (h₂ : (2 : K) ≠ 0) : (model K).IsElliptic :=
  (isElliptic_legendre_iff_ne_zero _ h₂).mpr
    ⟨neg_ne_zero.mpr one_ne_zero, fun h => h₂ (by linear_combination -h)⟩

/-- The actual algebraic j-invariant of the model. -/
theorem model_j (h₂ : (2 : K) ≠ 0) :
    let := model_isElliptic h₂
    (model K).j = 1728 := by
  let := model_isElliptic h₂
  apply (legendre_j_eq_iff_eval_zero (-1 : K) 1728 h₂).mpr
  rw [legendreFibrePolynomial_eval]
  ring

private theorem coeff_one_add_C_mul_X_pow (a : K) (m k : ℕ) (hk : k ≤ m) :
    PowerSeries.coeff k ((1 + PowerSeries.C a * PowerSeries.X : K⟦X⟧)^m) =
      (m.choose k : K) * a^k := by
  rw [add_comm, add_pow, map_sum]
  have term (j : ℕ) :
      PowerSeries.coeff k ((PowerSeries.C a * PowerSeries.X)^j *
        1^(m-j) * (m.choose j : K⟦X⟧)) =
      (m.choose j : K) * (if k = j then a^j else 0) := by
    rw [one_pow, _root_.mul_one, mul_pow, ← map_pow (PowerSeries.C : K →+* K⟦X⟧),
      PowerSeries.coeff_mul_natCast, PowerSeries.coeff_C_mul_X_pow]
    exact mul_comm _ _
  simp only [term]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

private theorem coeff_one_sub_X_pow (m k : ℕ) (hk : k ≤ m) :
    PowerSeries.coeff k ((1 - PowerSeries.X : K⟦X⟧)^m) =
      (m.choose k : K) * (-1 : K)^k := by
  simpa [sub_eq_add_neg] using coeff_one_add_C_mul_X_pow (-1 : K) m k hk

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The Hasse invariant of the short model is nonzero at primes equal to one modulo four. -/
theorem model_ordinary (hp : p % 4 = 1) (h₂ : (2 : K) ≠ 0) :
    let := model_isElliptic h₂
    (model K).IsOrdinary p := by
  let := model_isElliptic h₂
  let k := p / 4
  have hp' : p = 4*k+1 := by dsimp [k]; omega
  have hm : p = 2*(2*k)+1 := by omega
  obtain ⟨u, hu, h0⟩ := IgusaLegendreHasse.exists_inverse_sqrt (-1 : K) h₂
  apply not_isSupersingular.mp
  rw [isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero, ←
    IgusaHasseCoordinate.coeff_pullback p _ u h0, IgusaLegendreHasse.pullback _ h₂ u hu,
    IgusaLegendreBinomial.coeff_pred_eq_coeff_pow_of_sq_mul_eq_one hm _ u hu h0]
  have hr : IgusaLegendreHasse.radicand (-1 : K) = (1 - PowerSeries.X^4 : K⟦X⟧) := by
    simp only [IgusaLegendreHasse.radicand, map_neg, map_one]
    ring
  rw [hr, show p-1 = 4*k by omega]
  let e := PowerSeries.expand (R := K) 4 (by decide)
  have he : e ((1 - PowerSeries.X : K⟦X⟧)^(2*k)) = (1 - PowerSeries.X^4)^(2*k) := by
    simp [e]
  rw [← he]
  change PowerSeries.coeff (4*k) (PowerSeries.expand 4 (by decide)
    ((1 - PowerSeries.X : K⟦X⟧)^(2*k))) ≠ 0
  rw [PowerSeries.coeff_expand_mul, coeff_one_sub_X_pow _ _ (by omega)]
  apply mul_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro h
  have hd := (CharP.cast_eq_zero_iff K p _).mp h
  have hd' : p ∣ (2*k).factorial :=
    Nat.dvd_trans hd ⟨k.factorial * (2*k-k).factorial, by
      rw [← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)]⟩
  have hx := (Fact.out : p.Prime).dvd_factorial.mp hd'
  omega

variable {i : K} (hi : i ^ 2 = -1)

include hi in
private theorem i_ne_zero : i ≠ 0 := by
  rintro rfl
  norm_num at hi

/-- Multiplication by a square root of `-1` on the short Weierstrass model,
given by its admissible coordinate change. -/
def quarterTurn : VariableChange K :=
  ⟨Units.mk0 i (i_ne_zero hi), 0, 0, 0⟩

theorem quarterTurn_smul : quarterTurn hi • model K = model K := by
  have hi4 : i ^ 4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, hi]; ring
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
  · simp [model, legendre, variableChange_a₁, quarterTurn]
  · simp [model, legendre, variableChange_a₂, quarterTurn]
  · simp [model, legendre, variableChange_a₃, quarterTurn]
  · simp [model, legendre, variableChange_a₄, quarterTurn, inv_pow, hi4]
  · simp [model, legendre, variableChange_a₆, quarterTurn]

theorem quarterTurn_sq : quarterTurn hi * quarterTurn hi = (model K).negVariableChange := by
  apply VariableChange.ext
  · apply Units.ext
    change i * i = -1
    rwa [← pow_two]
  · simp [VariableChange.mul_def, quarterTurn, negVariableChange, model, legendre]
  · simp [VariableChange.mul_def, quarterTurn, negVariableChange, model, legendre]
  · simp [VariableChange.mul_def, quarterTurn, negVariableChange, model, legendre]

private def pointsEquivOfPullback {S S' X Y : Scheme} {a : S' ⟶ S} {g : X ⟶ Y}
    {f : Y ⟶ S} {f' : X ⟶ S'} (h : IsPullback g f' f a) :
    (Over.mk a ⟶ Over.mk f) ≃ (Over.mk (𝟙 S') ⟶ Over.mk f') where
  toFun x := Over.homMk (h.lift x.left (𝟙 _) (by simpa using Over.w x)) (h.lift_snd _ _ _)
  invFun x := Over.homMk (x.left ≫ g) (by
    change (x.left ≫ g) ≫ f = a
    rw [Category.assoc, h.w, ← Category.assoc]
    exact (congrArg (· ≫ a) (Over.w x)).trans (Category.id_comp a))
  left_inv x := Over.OverMorphism.ext (h.lift_fst _ _ _)
  right_inv x := by
    apply Over.OverMorphism.ext
    apply h.hom_ext
    · exact h.lift_fst _ _ _
    · exact (h.lift_snd _ _ _).trans (Over.w x).symm

/-- An ordinary Weierstrass equation has the expected geometric p-torsion on its
associated elliptic scheme. -/
theorem geometricOrdinary_of_ordinary (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : W.IsOrdinary p) : IsGeometricallyOrdinary W.toEllipticCurveGeom p := by
  intro s
  classical
  let Ω := AlgebraicClosure ((Spec (.of K)).residueField s)
  let a := (Spec (.of K)).fromSpecAlgebraicClosure s
  let φ : K →+* Ω := (Spec.preimage a).hom
  let : Algebra K Ω := φ.toAlgebra
  have ha : Spec.map (CommRingCat.ofHom φ) = a := Spec.map_preimage a
  change Nat.card (Over.mk a ⟶ (W.toEllipticCurveGeom.torsion p).X) = p
  rw [← ha]
  let g := W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ
  let z := W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ
  let h := EllipticCurveGeom.isPullback_torsionMap (n := (p : ℤ)) g z
  let W' := W.map φ
  let : CharP Ω p := charP_of_injective_algebraMap φ.injective p
  have hW' : W'.IsOrdinary p := (W.isOrdinary_baseChange_iff Ω).mpr hW
  have hc : Nat.card (AddSubgroup.torsionBy W'.toAffine.Point (p : ℤ)) = p := by
    simpa only [pow_one] using IgusaOrdinaryFiber.card_torsion_of_ordinary p W'
      (e := 1) one_ne_zero (Fact.out : p.Prime) hW'
  let q := W'.toEllipticCurveGeomTorsionPointsMulEquiv (p : ℤ)
  exact (Nat.card_congr (pointsEquivOfPullback h)).trans
    ((Nat.card_congr (q.toEquiv.trans Multiplicative.toAdd)).trans hc)

private def projectiveTurn : (model K).projModel ≅ (model K).projModel :=
  eqToIso (congrArg projModel (quarterTurn_smul hi).symm) ≪≫
    (model K).projModelVariableChangeIso (quarterTurn hi)

private theorem projectiveTurn_over :
    (projectiveTurn hi).hom ≫ (model K).projModelOver = (model K).projModelOver := by
  simp only [projectiveTurn, Iso.trans_hom, eqToIso.hom, Category.assoc,
    projModelVariableChangeIso_hom_projModelOver]
  exact eqToHom_projModelOver (quarterTurn_smul hi).symm

private theorem projectiveTurn_zero :
    (model K).projModelZero ≫ (projectiveTurn hi).hom = (model K).projModelZero := by
  have h := eqToHom_naturality (fun V : WeierstrassCurve K => V.projModelZero)
    (quarterTurn_smul hi).symm
  rw [eqToHom_refl, Category.id_comp] at h
  simp only [projectiveTurn, Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc, h, projModelZero_projModelVariableChangeIso_hom]

/-- The order-four automorphism as an actual pointed elliptic family morphism over
the ground field. -/
def ellipticTurn (h₂ : (2 : K) ≠ 0) :
    let := model_isElliptic h₂
    NajmanSupersingular.weierstrassEllObj (model K) ⟶ NajmanSupersingular.weierstrassEllObj (model K) := by
  let := model_isElliptic h₂
  let E := (model K).toEllipticCurveGeom
  let e := (model K).toEllipticCurveGeomIso
  let q := projectiveTurn hi
  let f := e.hom ≫ q.hom ≫ e.inv
  have hOverInv : e.inv ≫ E.structureMap = (model K).projModelOver := by
    rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
  have hZeroInv : (model K).projModelZero ≫ e.inv = E.zero := by
    rw [← zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hfOver : f ≫ E.structureMap = E.structureMap := by
    simp only [f, Category.assoc, hOverInv,
      show q.hom ≫ (model K).projModelOver = _ from projectiveTurn_over hi]
    exact (model K).toEllipticCurveGeomIso_hom_projModelOver
  have hfZero : E.zero ≫ f = E.zero := by
    change E.zero ≫ e.hom ≫ q.hom ≫ e.inv = _
    rw [← Category.assoc E.zero e.hom, zero_toEllipticCurveGeomIso_hom,
      ← Category.assoc, show (model K).projModelZero ≫ q.hom = _ from projectiveTurn_zero hi,
      hZeroInv]
  let : IsIso f := inferInstanceAs (IsIso (e.hom ≫ q.hom ≫ e.inv))
  exact ⟨𝟙 _, Category.id_comp _, f,
    IsPullback.of_horiz_isIso (fst := f) (g := 𝟙 (Spec (.of K)))
      ⟨hfOver.trans (Category.comp_id _).symm⟩,
    hfZero.trans (Category.id_comp _).symm⟩

private theorem projectiveTurn_sq :
    (projectiveTurn hi).hom ≫ (projectiveTurn hi).hom = (model K).projModelNeg := by
  let C := quarterTurn hi
  let h := quarterTurn_smul hi
  have hC := eqToHom_iso_hom_naturality (fun U : VariableChange K =>
    (model K).projModelVariableChangeIso U) (quarterTurn_sq hi)
  rw [eqToHom_refl, Category.comp_id] at hC
  have hm := congrArg Iso.hom ((model K).projModelVariableChangeIso_mul C C)
  simp only [Iso.trans_hom, eqToIso.hom] at hm
  simp only [projectiveTurn, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [eqToHom_iso_hom_naturality_assoc (fun V : WeierstrassCurve K =>
    V.projModelVariableChangeIso C) h.symm]
  change eqToHom _ ≫ eqToHom _ ≫ ((C • model K).projModelVariableChangeIso C).hom ≫
    ((model K).projModelVariableChangeIso C).hom = _
  rw [(eqToHom_comp_iff _ _ _).mp hm.symm]
  rw [hC, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]
  unfold projModelNeg
  rfl

theorem ellipticTurn_total_sq (h₂ : (2 : K) ≠ 0) :
    let := model_isElliptic h₂
    (ellipticTurn hi h₂).total ≫ (ellipticTurn hi h₂).total =
      (model K).toEllipticCurveGeom.neg := by
  let := model_isElliptic h₂
  let e := (model K).toEllipticCurveGeomIso
  let q := projectiveTurn hi
  change (e.hom ≫ q.hom ≫ e.inv) ≫ e.hom ≫ q.hom ≫ e.inv = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc q.hom q.hom,
    show q.hom ≫ q.hom = _ from projectiveTurn_sq hi]
  apply (cancel_mono e.hom).mp
  simp [e, Category.assoc]

private theorem generator_powers_of_prime_card {G : Type} [Group G]
    {l : ℕ} [Fact l.Prime] (hG : Nat.card G = l) (x y : G)
    (hx : orderOf x = l) (hy : orderOf y = l) :
    ∃ a : (ZMod l)ˣ, x ^ a.val.val = y := by
  let f (k : Fin l) := x ^ k.val
  have hf : Function.Injective f := by
    intro k j h
    apply Fin.ext
    have H := (pow_eq_pow_iff_modEq.mp h)
    rw [hx] at H
    change k.val % l = j.val % l at H
    simpa only [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt j.isLt] using H
  let : Finite G := Nat.finite_of_card_ne_zero (hG.trans_ne (Fact.out : l.Prime).ne_zero)
  have hs := (hf.bijective_of_nat_card_le (by rw [hG, Nat.card_fin])).surjective
  obtain ⟨k, hk⟩ := hs y
  have hk0 : k.val ≠ 0 := by
    intro h
    have hy' : y = 1 := hk.symm.trans (by simp [f, h])
    rw [hy', orderOf_one] at hy
    exact (Fact.out : l.Prime).ne_one hy.symm
  have hkcop : k.val.Coprime l :=
    ((Fact.out : l.Prime).coprime_iff_not_dvd.mpr (fun hm =>
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hm).not_gt k.isLt)).symm
  refine ⟨ZMod.unitOfCoprime k.val hkcop, ?_⟩
  change x ^ (k.val : ZMod l).val = y
  rw [ZMod.val_natCast_of_lt k.isLt]
  exact hk

variable [IsAlgClosed K]

private abbrev hchar := Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of K)

private theorem firstKernel_card (E : EllipticCurveGeom (Spec (.of K)))
    (hE : IsGeometricallyOrdinary E p) :
    Nat.card (Over.mk (𝟙 (Spec (.of K))) ⟶ (levelKernel E p hchar 1).X) = p := by
  let d := (levelKernel E p hchar 1).X.hom
  have : IsFinite d := levelKernel_isFinite E p hchar 1
  have : Flat d := levelKernel_flat E p hchar 1
  have : Etale d := levelKernel_etale E p hchar (step_etale_of_isGeometricallyOrdinary E p hchar hE) 1
  let x := IsLocalRing.closedPoint K
  change Nat.card (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk d) = p
  rw [Scheme.Hom.natCard_eq_finrank_of_etale d x]
  exact (levelKernel_finrank E p hchar 1 x).trans (pow_one _)

private theorem exists_firstGenerator (E : EllipticCurveGeom (Spec (.of K)))
    (hE : IsGeometricallyOrdinary E p) :
    Nonempty (FullGenerator E p hchar 0) := by
  let G := (Over.mk (𝟙 (Spec (.of K))) ⟶ (levelKernel E p hchar 1).X)
  have hc : Nat.card G = p := firstKernel_card E hE
  let : Finite G := Nat.finite_of_card_ne_zero (hc.trans_ne (Fact.out : p.Prime).ne_zero)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hc.symm ▸ dvd_rfl)
  exact ⟨⟨g, hg.trans (pow_one p).symm⟩⟩

private theorem residual_scales_firstGenerator (E : EllipticCurveGeom (Spec (.of K)))
    (hE : IsGeometricallyOrdinary E p)
    [IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hchar 0)]
    (a b : Over.mk (𝟙 (Spec (.of K))) ⟶ residualOver E p hchar 0) :
    ∃ u : (ZMod (p ^ (0 + 1)))ˣ, a ≫ residualUnit E p hchar 0 u = b := by
  let e := ordinaryPrimitiveEquiv E p hchar hE 0
  let x := (e a).val
  let y := (e b).val
  let : Fact (Nat.Prime (p ^ (0 + 1))) := ⟨by simpa only [Nat.zero_add, pow_one] using (Fact.out : p.Prime)⟩
  have hc := (firstKernel_card E hE).trans (pow_one p).symm
  obtain ⟨u, hu⟩ := generator_powers_of_prime_card hc x y (e a).property (e b).property
  have ha : x = a ≫ residualIncl E p hchar 0 := ordinaryPrimitiveEquiv_value E p hchar hE 0 a
  have hb : y = b ≫ residualIncl E p hchar 0 := ordinaryPrimitiveEquiv_value E p hchar hE 0 b
  refine ⟨u, (cancel_mono (residualIncl E p hchar 0)).mp ?_⟩
  rw [Category.assoc, residualUnit_comp, ← Category.assoc, ← ha, ← hb, kernelUnits_hom,
    comp_kernelPower]
  exact hu

private abbrev fieldCurve (E : EllipticCurveGeom (Spec (.of K))) : EllObj (Spec (.of K)) :=
  EllObj.mk _ (𝟙 _) E

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private def primitiveTurn (E : EllipticCurveGeom (Spec (.of K)))
    (f : fieldCurve E ⟶ fieldCurve E) (hf : f.base = 𝟙 _) :
    residualOver E p hchar 0 ⟶ residualOver E p hchar 0 := by
  let B := residualOver E p hchar 0
  let g : B.left ⟶ B.left :=
    familyPrimitiveMap (E := fieldCurve E) (F := fieldCurve E) p hchar 0 f
  have hg : g ≫ B.hom = B.hom := by
    have H := (familyPrimitiveMap_isPullback
      (E := fieldCurve E) (F := fieldCurve E) p hchar 0 f).w
    rw [hf, Category.comp_id] at H
    exact H
  exact Over.homMk g hg

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private theorem primitiveTurn_eq_unit (E : EllipticCurveGeom (Spec (.of K)))
    (hE : IsGeometricallyOrdinary E p)
    [IsSchemeTheoreticallyDominant (fromGeneratorOpen E p hchar 0)]
    (f : fieldCurve E ⟶ fieldCurve E) (hf : f.base = 𝟙 _)
    (hsq : f.total ≫ f.total = E.neg)
    (a : Over.mk (𝟙 (Spec (.of K))) ⟶ residualOver E p hchar 0) :
    ∃ u : (ZMod (p ^ (0 + 1)))ˣ, u ^ 2 = -1 ∧
      a ≫ primitiveTurn E f hf = a ≫ residualUnit E p hchar 0 u := by
  let A := primitiveTurn E f hf
  let j := (primitiveIdeal E p hchar 0).subschemeι
  have hbase : (f ≫ f).base = 𝟙 _ := by
    change f.base ≫ f.base = 𝟙 _
    rw [hf, Category.id_comp]
  have hs : A ≫ A = residualUnit E p hchar 0 (-1) := by
    apply Over.OverMorphism.ext
    apply (cancel_mono j).mp
    change (familyPrimitiveMap p hchar 0 f ≫ familyPrimitiveMap p hchar 0 f) ≫ j = _
    rw [← familyPrimitiveMap_comp]
    exact (IgusaTameAction.primitiveProjection_neg p hbase
      (⟨(f ≫ f).total, (f ≫ f).isPullback, (f ≫ f).zero_total⟩ : FamilyPullback E E (f ≫ f).base)
      hsq hchar 0).trans (IgusaTameAction.residualUnit_negOne_subschemeι E p hchar 0).symm
  obtain ⟨u, hu⟩ := residual_scales_firstGenerator E hE a (a ≫ A)
  have hc : A ≫ residualUnit E p hchar 0 u = residualUnit E p hchar 0 u ≫ A := by
    apply Over.OverMorphism.ext
    exact primitiveProjection_unit ⟨f.total, f.isPullback, f.zero_total⟩ p hchar 0 u
  have hm : residualUnit E p hchar 0 (u*u) =
      residualUnit E p hchar 0 u ≫ residualUnit E p hchar 0 u := by
    simp only [← residualUnits_hom, map_mul, Aut.mul_asIso, Iso.trans_hom]
  have he : a ≫ residualUnit E p hchar 0 (u*u) = a ≫ residualUnit E p hchar 0 (-1) := by
    rw [hm, ← Category.assoc, hu, Category.assoc, hc, ← Category.assoc, hu, Category.assoc, hs]
  have horder : orderOf (a ≫ residualIncl E p hchar 0) = p ^ (0 + 1) :=
    (congrArg orderOf (ordinaryPrimitiveEquiv_value E p hchar hE 0 a)).symm.trans
      (ordinaryPrimitiveEquiv E p hchar hE 0 a).property
  refine ⟨u, ?_, hu.symm⟩
  rw [pow_two]
  apply unit_eq_of_same_generator E p hchar (0 + 1) (a ≫ residualIncl E p hchar 0) horder
  have H := congrArg (· ≫ residualIncl E p hchar 0) he
  simpa only [Category.assoc, residualUnit_comp] using H

variable {N : ℕ} [NeZero N] (T : Mark K p N)

private abbrev ModelMarks (W : WeierstrassCurve K) [W.IsElliptic] :=
  (gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- A pointed elliptic family automorphism squaring to negation gives a fixed
point of a joint first-level action on the fine ordinary fibre. -/
theorem first_fine_point_fixed_of_square_neg (W : WeierstrassCurve K) [W.IsElliptic]
    (hOrd : IsGeometricallyOrdinary W.toEllipticCurveGeom p)
    (f : weierstrassEllObj W ⟶ weierstrassEllObj W) (hf : f.base = 𝟙 _)
    (hfSq : f.total ≫ f.total = W.toEllipticCurveGeom.neg)
    (α : ModelMarks (N := N) W)
    (hα : classifyFullLevel (X := weierstrassEllObj W) α (closedPoint K) ∈ connectedComponent T.point) :
    ∃ (u : (ZMod (p ^ 1))ˣ) (t : SL(2, ZMod N)) (x : Spec (.of K) ⟶ T.positive 0),
      u ^ 2 = -1 ∧ x ≫ T.jointMap T.stable 0 (u, t) = x ∧
        x ≫ T.projection 0 = componentSection T α hα := by
  classical
  let E := W.toEllipticCurveGeom
  let β := (gamma (Spec (.of K)) N).map f.op α
  let e := fullLevelEquivBasis W N T.tame
  obtain ⟨g, hg⟩ := (basisMatrixEquiv (e α)).surjective (e β)
  have he : changeMark (E := weierstrassEllObj W) g α = β :=
    e.injective ((basis_changeMark W T.tame g α).trans hg)
  have hdet : Matrix.GeneralLinearGroup.det g = 1 :=
    (fullLevelWeilPairing_changeMark_eq_iff_det_one T.tame W α g).mp
      ((congrArg (fullLevelWeilPairing W N T.tame) he).trans (fullLevelWeilPairing_map f hf N T.tame α))
  let t := Matrix.SpecialLinearGroup.toGLKerEquiv.symm ⟨g, hdet⟩
  have ht : Matrix.SpecialLinearGroup.toGL t = g :=
    congrArg Subtype.val (Matrix.SpecialLinearGroup.toGLKerEquiv.apply_symm_apply ⟨g, hdet⟩)
  have hβ : classifyFullLevel (X := weierstrassEllObj W)
      (changeMark (Matrix.SpecialLinearGroup.toGL t) α) (closedPoint K) ∈ connectedComponent T.point := by
    rw [ht, he, classifyFullLevel_map, hf, Category.id_comp]
    exact hα
  let U := componentFamily K N T.tame T.fine T.point
  let A : weierstrassEllObj W ⟶ U := componentClassifyFamily T α hα
  let B : U ⟶ U := componentFamilyMap T.tame T.fine T.point T.stable t
  have hAB : A ≫ B = f ≫ A := by
    change componentClassifyFamily T α hα ≫
      componentFamilyMap T.tame T.fine T.point T.stable t = f ≫ componentClassifyFamily T α hα
    rw [componentClassifyFamily_changeMark T T.stable α hα t hβ]
    symm
    apply eq_componentClassifyFamily_of_mark T _ hβ
    rw [op_comp, Functor.map_comp_apply]
    have H := congrArg (fun m : ModelMarks (N := N) W => (gamma (Spec (.of K)) N).map f.op m)
      (componentClassifyFamily_mark T α hα)
    have H' : changeMark (E := weierstrassEllObj W) (Matrix.SpecialLinearGroup.toGL t) α = β := by
      rwa [ht]
    exact H.trans H'.symm
  let : IsIso (fromGeneratorOpen E p hchar 0) := isIso_fromGeneratorOpen E p hchar hOrd 0
  obtain ⟨g₀⟩ := exists_firstGenerator E hOrd
  let d := (ordinaryPrimitiveEquiv E p hchar hOrd 0).symm g₀
  obtain ⟨u, hu, hd⟩ := primitiveTurn_eq_unit E hOrd f hf hfSq d
  let m := familyPrimitiveMap p hchar 0 A
  let x : Spec (.of K) ⟶ T.positive 0 := d.left ≫ m
  have ha :
      d.left ≫ (primitiveTurn E f hf).left = d.left ≫ (residualUnit E p hchar 0 u).left := by
    simpa only [Over.comp_left] using congrArg (fun z => z.left) hd
  have hAct : x ≫ T.jointMap T.stable 0 (1, t) =
      d.left ≫ (residualUnit E p hchar 0 u).left ≫ m := by
    rw [jointMap_tame_only]
    change (d.left ≫ m) ≫ familyPrimitiveMap p hchar 0 B = _
    rw [Category.assoc, ← familyPrimitiveMap_comp, hAB, familyPrimitiveMap_comp, ← Category.assoc]
    change (d.left ≫ (primitiveTurn E f hf).left) ≫ m = _
    rw [ha, Category.assoc]
  let c := componentChar K N T.tame T.fine T.point p
  let C := (markedFamily T).curve
  have hUnit : m ≫ (residualUnit C p c 0 u⁻¹).left =
      (residualUnit E p hchar 0 u⁻¹).left ≫ m := by
    let c₀ := Scheme.natCast_eq_zero_of_hom A.base c
    let P : FamilyPullback (weierstrassEllObj W).curve C A.base :=
      ⟨A.total, A.isPullback, A.zero_total⟩
    let : IsIso (fromGeneratorOpen (weierstrassEllObj W).curve p c₀ 0) :=
      isIso_fromGeneratorOpen (weierstrassEllObj W).curve p c₀ hOrd 0
    exact primitiveProjection_unit P p c 0 u⁻¹
  have hcancel : (residualUnit E p hchar 0 u).left ≫ (residualUnit E p hchar 0 u⁻¹).left =
      𝟙 _ := by
    have H := congrArg (fun a : Aut (residualOver E p hchar 0) => a.asIso.hom.left)
      (map_mul (residualUnits E p hchar 0) u⁻¹ u)
    simpa only [inv_mul_cancel, map_one, Aut.one_asIso, Iso.refl_hom, Over.id_left,
      Aut.mul_asIso, Iso.trans_hom, residualUnits_hom, Over.comp_left] using H.symm
  have hxProj : x ≫ T.projection 0 = componentSection T α hα := by
    have H := (familyPrimitiveMap_isPullback p hchar 0 A).w
    change (d.left ≫ m) ≫ T.projection 0 = A.base
    rw [Category.assoc, show m ≫ T.projection 0 = _ from H, ← Category.assoc]
    exact (congrArg (· ≫ A.base) (Over.w d)).trans (Category.id_comp _)
  refine ⟨u, t, x, hu, ?_, hxProj⟩
  rw [show (u, t) = (1, t) * (u, 1) by simp, T.jointMap_mul, ← Category.assoc, hAct,
    T.jointMap_unit]
  change (d.left ≫ (residualUnit E p hchar 0 u).left ≫ m) ≫
    (residualUnit C p c 0 u⁻¹).left = d.left ≫ m
  rw [Category.assoc, Category.assoc, hUnit, ← Category.assoc
    (residualUnit E p hchar 0 u).left, hcancel, Category.id_comp]

/-- For primes equal to one modulo four, the first fine ordinary Igusa fibre
over the explicit model with j-invariant 1728 has a fixed point for a joint
action whose unit coordinate squares to minus one. -/
theorem fixed_fine_first_point (hp : p % 4 = 1) (h₂ : (2 : K) ≠ 0) :
    let := model_isElliptic h₂
    ∀ (α : ModelMarks (N := N) (model K))
      (hα : classifyFullLevel (X := weierstrassEllObj (model K)) α (closedPoint K) ∈
        connectedComponent T.point),
    ∃ (u : (ZMod (p ^ 1))ˣ) (t : SL(2, ZMod N)) (x : Spec (.of K) ⟶ T.positive 0),
      u ^ 2 = -1 ∧ x ≫ T.jointMap T.stable 0 (u, t) = x ∧
        x ≫ T.projection 0 = componentSection T α hα := by
  dsimp only
  let : (model K).IsElliptic := model_isElliptic h₂
  intro α hα
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) zero_lt_two
  exact first_fine_point_fixed_of_square_neg T (model K)
    (geometricOrdinary_of_ordinary (model K) (model_ordinary hp h₂))
    (ellipticTurn hi h₂) rfl (ellipticTurn_total_sq hi h₂) α hα

#print axioms model_ordinary
#print axioms quarterTurn_smul
#print axioms quarterTurn_sq
#print axioms geometricOrdinary_of_ordinary
#print axioms ellipticTurn
#print axioms ellipticTurn_total_sq
#print axioms primitiveTurn_eq_unit
#print axioms fixed_fine_first_point

end
end IgusaEllipticDiamond
