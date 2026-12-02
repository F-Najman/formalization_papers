import IgusaPrimitiveChartFormalGroup
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.MvPowerSeries
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Divisor.FormalPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Frobenius.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy

/-!
# Multiplication on the projective Weierstrass formal point

The standard formal parameter is preserved by the descriptions of the addition and
multiplication maps on the projective Weierstrass model.
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open scoped PowerSeries

namespace IgusaPrimitiveChart

noncomputable section

universe u

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The formal Weierstrass point with parameter `s`. -/
def formalPoint {s : A⟦X⟧} (hs : PowerSeries.constantCoeff s = 0) :
    Spec (.of A⟦X⟧) ⟶ W.projModel :=
  Spec.map (CommRingCat.ofHom
    (PowerSeries.substAlgHom (R := A) (PowerSeries.HasSubst.of_constantCoeff_zero' hs)).toRingHom) ≫
      W.projModelFormalPoint

@[reassoc] theorem formalPoint_over {s : A⟦X⟧} (hs : PowerSeries.constantCoeff s = 0) :
    formalPoint W hs ≫ W.projModelOver =
      Spec.map (CommRingCat.ofHom (algebraMap A A⟦X⟧)) := by
  simp only [formalPoint, Category.assoc, W.projModelFormalPoint_projModelOver, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]

@[simp] theorem formalPoint_X :
    formalPoint W (PowerSeries.constantCoeff_X (R := A)) = W.projModelFormalPoint := by
  have h : (PowerSeries.substAlgHom (R := A) (PowerSeries.HasSubst.of_constantCoeff_zero'
      (PowerSeries.constantCoeff_X (R := A)))).toRingHom = RingHom.id A⟦X⟧ := by
    ext1 f
    simp [PowerSeries.coe_substAlgHom]
  rw [formalPoint, h]
  change Spec.map (𝟙 _) ≫ _ = _
  rw [Spec.map_id, Category.id_comp]

private theorem formalPoint_zero :
    formalPoint W (show PowerSeries.constantCoeff (0 : A⟦X⟧) = 0 from map_zero _) =
      Spec.map (CommRingCat.ofHom (algebraMap A A⟦X⟧)) ≫ W.projModelZero := by
  rw [formalPoint, ← W.SpecMap_constantCoeff_projModelFormalPoint, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp]
  apply congrArg (fun m ↦ Spec.map (CommRingCat.ofHom m) ≫ W.projModelFormalPoint)
  apply RingHom.ext
  intro f
  simp [PowerSeries.coe_substAlgHom, PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.algebraMap_eq]
  rfl

/-- Two formal points on the same Weierstrass model are equal exactly when their parameters agree. -/
theorem formalPoint_eq_iff {a b : A⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0) :
    formalPoint W ha = formalPoint W hb ↔ a = b := by
  refine ⟨?_, fun h ↦ by subst b; rfl⟩
  rw [formalPoint, formalPoint, W.SpecMap_substAlgHom_projModelFormalPoint,
    W.SpecMap_substAlgHom_projModelFormalPoint,
    WeierstrassCurve.projModelPoint_eq_projModelPoint_iff_of_apply_eq (by simp)]
  intro h
  simpa only [Matrix.cons_val] using congrFun h.2 0

/-- Substitution in a formal parameter corresponds to composition of the formal point. -/
theorem formalPoint_subst {a b : A⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0) :
    Spec.map (CommRingCat.ofHom (PowerSeries.substAlgHom (R := A)
        (PowerSeries.HasSubst.of_constantCoeff_zero' hb)).toRingHom) ≫ formalPoint W ha =
      formalPoint W (s := a.subst b)
        (by rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hb, ha, map_zero]) := by
  rw [formalPoint, formalPoint, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  apply RingHom.ext
  intro f
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    PowerSeries.coe_substAlgHom] using PowerSeries.subst_comp_subst_apply
      (R := A) (S := A) (T := A)
      (PowerSeries.HasSubst.of_constantCoeff_zero' ha)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hb) f

private theorem constantCoeff_addParam {a b : A⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    PowerSeries.constantCoeff (MvPowerSeries.subst ![a, b]
      (WeierstrassCurve.formalGroup W).toPowerSeries) = 0 := by
  apply MvPowerSeries.constantCoeff_subst_eq_zero (PowerSeries.hasSubst_pair ha hb)
    _ (WeierstrassCurve.formalGroup W).zero_constantCoeff
  intro i
  fin_cases i
  · exact ha
  · exact hb

private theorem formalPoint_add [W.IsElliptic] {a b : A⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    pullback.lift (formalPoint W ha) (formalPoint W hb)
        ((formalPoint_over W ha).trans (formalPoint_over W hb).symm) ≫
      W.additionMorphism = formalPoint W (constantCoeff_addParam W ha hb) := by
  simp only [formalPoint, WeierstrassCurve.SpecMap_substAlgHom_projModelFormalPoint]
  have ha' := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have hb' := PowerSeries.HasSubst.of_constantCoeff_zero' hb
  have hY := W.isUnit_dblAddY_subst_formalW ha' hb'
  rw [W.lift_projModelPoint_additionMorphism_of_isUnit_dblAddXYZ (m := 1) _ _
    (by simpa using hY), WeierstrassCurve.projModelPoint_eq_projModelPoint_iff]
  exact ⟨rfl, -hY.unit, by
    rw [W.dblAddXYZ_subst_formalW_eq_smul ha' hb', Units.smul_def, Units.val_neg,
      IsUnit.unit_spec]⟩

/-- Scheme multiplication by a natural number acts on the formal point by the actual
multiplication series of the Weierstrass formal group. -/
theorem projModelFormalPoint_mulBy [W.IsElliptic] (n : ℕ) :
    W.projModelFormalPoint ≫ W.projModelMulBy n =
      formalPoint W ((WeierstrassCurve.formalGroup W).constantCoeff_nsmulSeries n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, FormalGroup.nsmulSeries_zero, formalPoint_zero]
    rw [WeierstrassCurve.projModelMulBy, zpow_zero]
    change W.projModelFormalPoint ≫ (W.projModelOver ≫ W.projModelZero) = _
    rw [← Category.assoc, W.projModelFormalPoint_projModelOver]
  | succ n ih =>
    rw [Nat.cast_succ, W.comp_projModelMulBy_add]
    let ha := (WeierstrassCurve.formalGroup W).constantCoeff_nsmulSeries n
    let hb := PowerSeries.constantCoeff_X (R := A)
    have hright : W.projModelFormalPoint ≫ W.projModelMulBy 1 = formalPoint W hb := by
      rw [W.projModelMulBy_one, Category.comp_id, formalPoint_X]
    have hpair :
        pullback.lift (W.projModelFormalPoint ≫ W.projModelMulBy (n : ℤ))
          (W.projModelFormalPoint ≫ W.projModelMulBy 1) (by simp) =
        pullback.lift (formalPoint W ha) (formalPoint W hb)
          ((formalPoint_over W ha).trans (formalPoint_over W hb).symm) := by
      apply pullback.hom_ext
      · simpa only [pullback.lift_fst] using ih
      · simpa only [pullback.lift_snd] using hright
    rw [hpair, formalPoint_add]
    apply (formalPoint_eq_iff W _ _).mpr
    exact ((WeierstrassCurve.formalGroup W).nsmulSeries_succ n).symm

section Frobenius

variable (p : ℕ) [Fact p.Prime] [CharP A p]

theorem spec_frobenius_eq {R : Type u} [CommRing R] [CharP R p]
    (hR : (p : Γ(Spec (.of R), ⊤)) = 0) :
    (Spec (.of R)).frobenius p hR = Spec.map (CommRingCat.ofHom (frobenius R p)) := by
  symm
  convert Scheme.Spec_map_powRingHom (.of R) (CharP.cast_eq_zero R p) using 2
  apply CommRingCat.hom_ext
  ext1 x
  rfl

omit [CharP A p] in
theorem constantCoeff_X_pow_p :
    PowerSeries.constantCoeff ((PowerSeries.X : A⟦X⟧) ^ p) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (Fact.out : p.Prime).ne_zero]

private theorem formalW_frobenius :
    (W.map (frobenius A p)).formalW.subst ((PowerSeries.X : A⟦X⟧) ^ p) = W.formalW ^ p := by
  rw [← PowerSeries.expand_apply p (Fact.out : p.Prime).ne_zero,
    WeierstrassCurve.map_formalW, ← PowerSeries.map_expand]
  exact PowerSeries.map_frobenius_expand p (Fact.out : p.Prime).ne_zero

/-- Writing relative Frobenius in the standard formal coordinates gives the substitution
`X ↦ X^p`. This form uses the two projections to characterize the map to the twist. -/
theorem projModelFormalPoint_relativeFrobenius {G : W.projModel ⟶ (W.map (frobenius A p)).projModel}
    (hproj : G ≫ W.projModelBaseChange (frobenius A p) =
      W.projModel.frobenius p (Scheme.natCast_eq_zero_of_hom W.projModelOver
        (Scheme.natCast_spec_eq_zero (.of A))))
    (hover : G ≫ (W.map (frobenius A p)).projModelOver = W.projModelOver) :
    W.projModelFormalPoint ≫ G =
      formalPoint (W.map (frobenius A p)) (constantCoeff_X_pow_p (A := A) p) := by
  have : CharP A⟦X⟧ p := by
    refine ⟨fun n ↦ ⟨fun h ↦ (CharP.cast_eq_zero_iff A p n).mp ?_,
      fun h ↦ ?_⟩⟩
    · simpa only [map_natCast, map_zero] using congrArg PowerSeries.constantCoeff h
    · rw [← map_natCast (PowerSeries.C (R := A)), (CharP.cast_eq_zero_iff A p n).mpr h, map_zero]
  apply (W.isPullback_projModelBaseChange (frobenius A p)).hom_ext
  · rw [Category.assoc, hproj, ← Scheme.frobenius_naturality
      (Scheme.natCast_spec_eq_zero (.of A⟦X⟧))
      (Scheme.natCast_eq_zero_of_hom W.projModelOver (Scheme.natCast_spec_eq_zero (.of A))),
      spec_frobenius_eq,
      formalPoint, WeierstrassCurve.SpecMap_substAlgHom_projModelFormalPoint,
      WeierstrassCurve.projModelPoint_projModelBaseChange, W.projModelFormalPoint_def,
      WeierstrassCurve.SpecMap_projModelPoint,
      WeierstrassCurve.projModelPoint_eq_projModelPoint_iff_of_apply_eq (by simp)]
    refine ⟨(RingHom.frobenius_comm (algebraMap A A⟦X⟧) p).symm, ?_⟩
    funext j
    fin_cases j
    · simp [frobenius_def]
    · simp
    · simpa [frobenius_def] using (formalW_frobenius W p).symm
  · rw [Category.assoc, hover, W.projModelFormalPoint_projModelOver, formalPoint_over]

/-- The Verschiebung morphism has the formal Verschiebung series. The relation
`F ≫ V = [p]` identifies the two series after the injective substitution `X ↦ X^p`. -/
theorem projModelFormalPoint_verschiebung [W.IsElliptic]
    {G : W.projModel ⟶ (W.map (frobenius A p)).projModel}
    {H : (W.map (frobenius A p)).projModel ⟶ W.projModel}
    (hG : W.projModelFormalPoint ≫ G =
      formalPoint (W.map (frobenius A p)) (constantCoeff_X_pow_p (A := A) p))
    (hH0 : (W.map (frobenius A p)).projModelZero ≫ H = W.projModelZero)
    (hHover : H ≫ W.projModelOver = (W.map (frobenius A p)).projModelOver)
    (hGH : G ≫ H = W.projModelMulBy p) :
    (W.map (frobenius A p)).projModelFormalPoint ≫ H =
      formalPoint W (constantCoeff_verschiebungSeries (WeierstrassCurve.formalGroup W) p 0) := by
  obtain ⟨s, hs, hEq, he⟩ := WeierstrassCurve.exists_projModelFormalPoint_comp_eq hH0 hHover
  have hformal : (W.map (frobenius A p)).projModelFormalPoint ≫ H = formalPoint W hs := by
    rw [formalPoint, WeierstrassCurve.SpecMap_substAlgHom_projModelFormalPoint, he]
  have hpow := constantCoeff_X_pow_p (A := A) p
  have hsub : PowerSeries.constantCoeff (s.subst ((PowerSeries.X : A⟦X⟧) ^ p)) = 0 := by
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hpow, hs, map_zero]
  have hcomp : formalPoint W hsub =
      formalPoint W ((WeierstrassCurve.formalGroup W).constantCoeff_nsmulSeries p) := by
    rw [← formalPoint_subst W hs hpow, ← hformal, ← Category.assoc]
    change formalPoint (W.map (frobenius A p)) hpow ≫ H = _
    rw [← hG, Category.assoc, hGH, projModelFormalPoint_mulBy]
  rw [hformal]
  apply (formalPoint_eq_iff W _ _).mpr
  apply PowerSeries.expand_injective p (Fact.out : p.Prime).ne_zero
  rw [expand_verschiebungSeries, iterateFrobenius_zero, FormalGroup.map_id,
    PowerSeries.expand_apply]
  exact (formalPoint_eq_iff W _ _).mp hcomp

section Geometric

open TauCeti.AlgebraicGeometry

variable [W.IsElliptic] (hA : (p : Γ(Spec (.of A), ⊤)) = 0)

private abbrev E := WeierstrassCurve.toEllipticCurveGeom W

private def twistIso (g : Spec (.of A) ⟶ Spec (.of A))
    (hg : g = Spec.map (CommRingCat.ofHom (frobenius A p))) :
    ((E W).baseChange g).carrier ≅ (W.map (frobenius A p)).projModel := by
  subst g
  exact W.toEllipticCurveGeomBaseChangeIso (frobenius A p)

@[reassoc]
private theorem twistIso_fst (g : Spec (.of A) ⟶ Spec (.of A))
    (hg : g = Spec.map (CommRingCat.ofHom (frobenius A p))) :
    (twistIso W p g hg).hom ≫ W.projModelBaseChange (frobenius A p) =
      ((E W).baseChangeIso g).hom ≫ pullback.fst _ _ ≫
        (WeierstrassCurve.toEllipticCurveGeomIso W).hom := by
  subst g
  exact W.toEllipticCurveGeomBaseChangeIso_hom_projModelBaseChange (frobenius A p)

@[reassoc]
private theorem twistIso_snd (g : Spec (.of A) ⟶ Spec (.of A))
    (hg : g = Spec.map (CommRingCat.ofHom (frobenius A p))) :
    (twistIso W p g hg).hom ≫ (W.map (frobenius A p)).projModelOver =
      ((E W).baseChange g).structureMap := by
  subst g
  exact W.toEllipticCurveGeomBaseChangeIso_hom_projModelOver (frobenius A p)

@[reassoc]
private theorem twistIso_zero (g : Spec (.of A) ⟶ Spec (.of A))
    (hg : g = Spec.map (CommRingCat.ofHom (frobenius A p))) :
    ((E W).baseChange g).zero ≫ (twistIso W p g hg).hom =
      (W.map (frobenius A p)).projModelZero := by
  subst g
  exact W.zero_toEllipticCurveGeomBaseChangeIso_hom (frobenius A p)

private abbrev twistProjIso :=
  twistIso W p ((Spec (.of A)).frobenius p hA) (spec_frobenius_eq p hA)

private def projectedFrobenius : W.projModel ⟶ (W.map (frobenius A p)).projModel :=
  (WeierstrassCurve.toEllipticCurveGeomIso W).inv ≫
    ((E W).relativeFrobenius p hA).hom.hom.hom.left ≫ (twistProjIso W p hA).hom

/-- The actual geometric Verschiebung in the projective models before and after the
coefficient Frobenius twist. -/
def projectedVerschiebung : (W.map (frobenius A p)).projModel ⟶ W.projModel :=
  (twistProjIso W p hA).inv ≫ ((E W).verschiebung p hA).hom.hom.hom.left ≫
    (WeierstrassCurve.toEllipticCurveGeomIso W).hom

private theorem projectedFrobenius_formal :
    W.projModelFormalPoint ≫ projectedFrobenius W p hA =
      formalPoint (W.map (frobenius A p)) (constantCoeff_X_pow_p (A := A) p) := by
  apply projModelFormalPoint_relativeFrobenius W p
  · rw [projectedFrobenius, Category.assoc, Category.assoc, twistIso_fst,
      EllipticCurveGeom.relativeFrobenius_left_baseChangeIso_hom_assoc,
      Scheme.Hom.relativeFrobenius_fst_assoc,
      Scheme.frobenius_naturality, Iso.inv_hom_id_assoc]
  · rw [projectedFrobenius, Category.assoc, Category.assoc, twistIso_snd]
    have hw : ((E W).relativeFrobenius p hA).hom.hom.hom.left ≫
        ((E W).baseChange ((Spec (.of A)).frobenius p hA)).structureMap =
        (E W).structureMap := Over.w _
    rw [hw, ← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]

/-- Pulling the actual geometric Verschiebung back to the projective formal point gives
the Frobenius-factor power series. -/
theorem projectedVerschiebung_formal :
    (W.map (frobenius A p)).projModelFormalPoint ≫ projectedVerschiebung W p hA =
      formalPoint W (constantCoeff_verschiebungSeries (WeierstrassCurve.formalGroup W) p 0) := by
  apply projModelFormalPoint_verschiebung W p (G := projectedFrobenius W p hA)
    (projectedFrobenius_formal W p hA)
  · rw [← twistIso_zero W p _ (spec_frobenius_eq p hA), projectedVerschiebung,
      Category.assoc, Iso.hom_inv_id_assoc]
    simp
  · rw [projectedVerschiebung, Category.assoc, Category.assoc,
      W.toEllipticCurveGeomIso_hom_projModelOver]
    have hw : ((E W).verschiebung p hA).hom.hom.hom.left ≫ (E W).structureMap =
        ((E W).baseChange ((Spec (.of A)).frobenius p hA)).structureMap := Over.w _
    rw [hw, ← twistIso_snd W p _ (spec_frobenius_eq p hA), Iso.inv_hom_id_assoc]
  · rw [projectedFrobenius, projectedVerschiebung, W.projModelMulBy_eq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have h := congrArg (fun t : (E W).toCommGrp ⟶ (E W).toCommGrp ↦ t.hom.hom.hom.left)
      ((E W).relativeFrobenius_verschiebung p hA)
    change ((E W).relativeFrobenius p hA).hom.hom.hom.left ≫
      ((E W).verschiebung p hA).hom.hom.hom.left = _ at h
    have h' : ((E W).relativeFrobenius p hA).hom.hom.hom.left ≫
        ((E W).verschiebung p hA).hom.hom.hom.left = ((E W).mulBy (p : ℤ)).left := by
      simpa using h
    exact congrArg (fun m ↦ (WeierstrassCurve.toEllipticCurveGeomIso W).inv ≫
      m ≫ (WeierstrassCurve.toEllipticCurveGeomIso W).hom) h'

end Geometric

end Frobenius

end
end IgusaPrimitiveChart
