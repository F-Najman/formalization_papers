import IgusaPrimitiveChartSchemeActions
import IgusaPrimitiveChartSchemeCompare

/-!
# The Verschiebung tower on projective Weierstrass formal points

We carry a pointed Weierstrass model along actual scheme Frobenius twists, and compare the
geometric Verschiebung at each step with the formal series. Composing the steps gives the
full and smaller kernel equations on the upper formal point.
-/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open scoped PowerSeries

namespace IgusaPrimitiveChart

noncomputable section

universe u

variable {A : Type u} [CommRing A]

/-- A pointed Weierstrass model of an elliptic curve over an affine base. -/
structure PointedModel (E : EllipticCurveGeom (Spec (.of A))) (W : WeierstrassCurve A) where
  iso : E.carrier ≅ W.projModel
  over_eq : iso.hom ≫ W.projModelOver = E.structureMap
  zero_eq : E.zero ≫ iso.hom = W.projModelZero

namespace PointedModel

variable {E : EllipticCurveGeom (Spec (.of A))} {W : WeierstrassCurve A} (P : PointedModel E W)

private theorem inv_over : P.iso.inv ≫ E.structureMap = W.projModelOver := by
  rw [← P.over_eq, Iso.inv_hom_id_assoc]

private theorem inv_zero : W.projModelZero ≫ P.iso.inv = E.zero := by
  rw [← P.zero_eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The projective formal point read on the elliptic scheme. -/
def point : Spec (.of A⟦X⟧) ⟶ E.carrier := W.projModelFormalPoint ≫ P.iso.inv

theorem point_over : P.point ≫ E.structureMap =
    Spec.map (CommRingCat.ofHom (algebraMap A A⟦X⟧)) := by
  rw [point, Category.assoc, P.inv_over, W.projModelFormalPoint_projModelOver]

variable (p : ℕ) [Fact p.Prime] [CharP A p] (hA : (p : Γ(Spec (.of A), ⊤)) = 0)

private abbrev frobBase : Spec (.of A) ⟶ Spec (.of A) :=
  (Spec (.of A)).frobenius p hA

private abbrev twistProj : (W.map (frobenius A p)).projModel ⟶ E.carrier :=
  W.projModelBaseChange (frobenius A p) ≫ P.iso.inv

private theorem isPullback_twistProj :
    IsPullback (P.twistProj p) (W.map (frobenius A p)).projModelOver
      E.structureMap (frobBase (A := A) p hA) := by
  rw [frobBase, spec_frobenius_eq p hA]
  have hi : IsPullback P.iso.inv W.projModelOver E.structureMap (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [P.inv_over, Category.comp_id]⟩
  simpa only [Category.comp_id] using (W.isPullback_projModelBaseChange (frobenius A p)).paste_horiz hi

private def twistedIso :
    (E.baseChange (frobBase (A := A) p hA)).carrier ≅ (W.map (frobenius A p)).projModel :=
  (E.isPullback_baseChange _).isoIsPullback _ _ (P.isPullback_twistProj p hA)

private theorem twistedIso_proj :
    (P.twistedIso p hA).hom ≫ W.projModelBaseChange (frobenius A p) =
      (E.baseChangeIso (frobBase (A := A) p hA)).hom ≫ pullback.fst _ _ ≫ P.iso.hom := by
  apply (cancel_mono P.iso.inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (E.isPullback_baseChange _).isoIsPullback_hom_fst _ _ (P.isPullback_twistProj p hA)

private theorem twistedIso_over :
    (P.twistedIso p hA).hom ≫ (W.map (frobenius A p)).projModelOver =
      (E.baseChange (frobBase (A := A) p hA)).structureMap :=
  (E.isPullback_baseChange _).isoIsPullback_hom_snd _ _ (P.isPullback_twistProj p hA)

private theorem twistedIso_zero :
    (E.baseChange (frobBase (A := A) p hA)).zero ≫ (P.twistedIso p hA).hom =
      (W.map (frobenius A p)).projModelZero := by
  apply (W.isPullback_projModelBaseChange (frobenius A p)).hom_ext
  · rw [Category.assoc, P.twistedIso_proj, EllipticCurveGeom.zero_baseChangeIso_hom_assoc,
      pullbackSection_fst_assoc, Category.assoc, P.zero_eq, WeierstrassCurve.projModelZero_projModelBaseChange,
      frobBase, spec_frobenius_eq p hA]
  · rw [Category.assoc, P.twistedIso_over, EllipticCurveGeom.zero_comp,
      WeierstrassCurve.projModelZero_projModelOver]

/-- The next coefficient twist identifies with the elliptic scheme's actual base change. -/
def twisted : PointedModel (E.baseChange (frobBase (A := A) p hA)) (W.map (frobenius A p)) where
  iso := P.twistedIso p hA
  over_eq := P.twistedIso_over p hA
  zero_eq := P.twistedIso_zero p hA

private def frobeniusInModel :
    W.projModel ⟶ (W.map (frobenius A p)).projModel :=
  P.iso.inv ≫ (E.relativeFrobenius p hA).hom.hom.hom.left ≫ (P.twisted p hA).iso.hom

private def verschiebungInModel :
    (W.map (frobenius A p)).projModel ⟶ W.projModel :=
  (P.twisted p hA).iso.inv ≫ (E.verschiebung p hA).hom.hom.hom.left ≫ P.iso.hom

private theorem frobeniusInModel_formal :
    W.projModelFormalPoint ≫ P.frobeniusInModel p hA =
      formalPoint (W.map (frobenius A p)) (constantCoeff_X_pow_p (A := A) p) := by
  apply projModelFormalPoint_relativeFrobenius W p
  · simp only [frobeniusInModel, Category.assoc, twisted, twistedIso_proj,
        EllipticCurveGeom.relativeFrobenius_left_baseChangeIso_hom_assoc,
        Scheme.Hom.relativeFrobenius_fst_assoc]
    rw [Scheme.frobenius_naturality, Iso.inv_hom_id_assoc]
  · have hw : (E.relativeFrobenius p hA).hom.hom.hom.left ≫
        (E.baseChange (frobBase (A := A) p hA)).structureMap = E.structureMap := Over.w _
    rw [frobeniusInModel, Category.assoc, Category.assoc, (P.twisted p hA).over_eq, hw, P.inv_over]

private theorem verschiebungInModel_formal [W.IsElliptic] :
    (W.map (frobenius A p)).projModelFormalPoint ≫ P.verschiebungInModel p hA =
      formalPoint W (constantCoeff_verschiebungSeries (WeierstrassCurve.formalGroup W) p 0) := by
  apply projModelFormalPoint_verschiebung W p (G := P.frobeniusInModel p hA)
    (P.frobeniusInModel_formal p hA)
  · rw [verschiebungInModel, ← Category.assoc, (P.twisted p hA).inv_zero]
    simpa using P.zero_eq
  · have hw : (E.verschiebung p hA).hom.hom.hom.left ≫ E.structureMap =
        (E.baseChange (frobBase (A := A) p hA)).structureMap := Over.w _
    rw [verschiebungInModel, Category.assoc, Category.assoc, P.over_eq, hw,
      (P.twisted p hA).inv_over]
  · rw [frobeniusInModel, verschiebungInModel]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have h := congrArg (fun t : E.toCommGrp ⟶ E.toCommGrp ↦ t.hom.hom.hom.left)
      (E.relativeFrobenius_verschiebung p hA)
    change (E.relativeFrobenius p hA).hom.hom.hom.left ≫
      (E.verschiebung p hA).hom.hom.hom.left = _ at h
    have h' : (E.relativeFrobenius p hA).hom.hom.hom.left ≫
        (E.verschiebung p hA).hom.hom.hom.left = (E.mulBy (p : ℤ)).left := by
      simpa using h
    have hi : IsPullback P.iso.inv W.projModelOver E.structureMap (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [P.inv_over, Category.comp_id]⟩
    have hp := W.projModelMulBy_comp_of_isPullback hi (by simp only [Category.id_comp, P.inv_zero])
      (p : ℤ)
    exact (congrArg (fun m ↦ P.iso.inv ≫ m ≫ P.iso.hom) h').trans
      (by rw [← Category.assoc, ← hp, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- An actual Verschiebung step between pointed models acts by the formal Verschiebung series. -/
theorem point_verschiebung [W.IsElliptic] :
    (P.twisted p hA).point ≫ (E.verschiebung p hA).hom.hom.hom.left =
      Spec.map (CommRingCat.ofHom
        (PowerSeries.substAlgHom (R := A) (PowerSeries.HasSubst.of_constantCoeff_zero'
          (constantCoeff_verschiebungSeries (WeierstrassCurve.formalGroup W) p 0))).toRingHom) ≫
          P.point := by
  have h := P.verschiebungInModel_formal p hA
  rw [← cancel_mono P.iso.hom, Category.assoc, point, Category.assoc]
  change ((W.map (frobenius A p)).projModelFormalPoint ≫ P.verschiebungInModel p hA) = _
  rw [h, formalPoint, point]
  simp [Category.assoc]

end PointedModel

section Tower

open IgusaOrdinaryScheme

variable (p : ℕ) [Fact p.Prime] [CharP A p]

/-- The projective equations associated with the actual tower of coefficient twists. -/
def twistEquation (W : WeierstrassCurve A) : ℕ → WeierstrassCurve A
  | 0 => W
  | n + 1 => (twistEquation W n).map (frobenius A p)

variable {E : EllipticCurveGeom (Spec (.of A))} {W : WeierstrassCurve A}
  (hA : (p : Γ(Spec (.of A), ⊤)) = 0) (P : PointedModel E W)

private theorem twistEquation_eq_map (n : ℕ) :
    twistEquation p W n = W.map (iterateFrobenius A p n) := by
  induction n with
  | zero => simp [twistEquation]
  | succ n ih =>
    rw [twistEquation, ih, WeierstrassCurve.map_map]
    congr 1
    ext1 x
    simp only [RingHom.comp_apply, iterateFrobenius_def, frobenius_def, pow_succ, pow_mul]

instance [W.IsElliptic] (n : ℕ) : (twistEquation p W n).IsElliptic := by
  rw [twistEquation_eq_map p n]
  infer_instance

/-- A pointed model at each step of the actual tower. -/
def models : (n : ℕ) → PointedModel (twist E p hA n) (twistEquation p W n)
  | 0 => P
  | n + 1 => (models n).twisted p hA

private abbrev towerV := verschiebungSeries (WeierstrassCurve.formalGroup W) p

private theorem series_twist_zero (n : ℕ) :
    verschiebungSeries (WeierstrassCurve.formalGroup (twistEquation p W n)) p 0 =
      towerV (W := W) p n := by
  apply PowerSeries.expand_injective p (Fact.out : p.Prime).ne_zero
  rw [expand_verschiebungSeries, expand_verschiebungSeries, iterateFrobenius_zero,
    FormalGroup.map_id, twistEquation_eq_map, WeierstrassCurve.map_formalGroup]

private abbrev specSubstitution {s : A⟦X⟧} (hs : PowerSeries.constantCoeff s = 0) :
    Spec (.of A⟦X⟧) ⟶ Spec (.of A⟦X⟧) :=
  Spec.map (CommRingCat.ofHom
    (PowerSeries.substAlgHom (R := A) (PowerSeries.HasSubst.of_constantCoeff_zero' hs)).toRingHom)

@[simp] private theorem specSubstitution_X :
    specSubstitution (PowerSeries.constantCoeff_X (R := A)) = 𝟙 _ := by
  rw [← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext1 f
  simp [PowerSeries.coe_substAlgHom]

private theorem specSubstitution_comp {a b : A⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0) :
    specSubstitution hb ≫ specSubstitution ha =
      specSubstitution (s := a.subst b)
        (by rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hb, ha, map_zero]) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext1 f
  simpa only [CommRingCat.hom_ofHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, PowerSeries.coe_substAlgHom] using PowerSeries.subst_comp_subst_apply
      (R := A) (S := A) (T := A)
      (PowerSeries.HasSubst.of_constantCoeff_zero' ha)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hb) f

/-- The relative Verschiebung on each tower model acts by formal substitution. -/
theorem point_step [W.IsElliptic] (n : ℕ) :
    (models p hA P (n + 1)).point ≫ (step E p hA n).hom.hom.hom.left =
      specSubstitution (constantCoeff_verschiebungSeries (WeierstrassCurve.formalGroup W) p n) ≫
        (models p hA P n).point := by
  have hh := (models p hA P n).point_verschiebung p hA
  refine hh.trans ?_
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext1 f
  simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    PowerSeries.coe_substAlgHom]
  rw [series_twist_zero]

/-- The actual tail Verschiebung acts by the tail series on a formal Weierstrass point. -/
theorem point_tail [W.IsElliptic] (n : ℕ) :
    (models p hA P (n + 1)).point ≫ (IgusaOrdinaryScheme.tail E p hA n).hom.hom.hom.left =
      specSubstitution (constantCoeff_tail (towerV (W := W) p)
          (constantCoeff_verschiebungSeries (WeierstrassCurve.formalGroup W) p) n) ≫
        (models p hA P 1).point := by
  induction n with
  | zero => simp [IgusaOrdinaryScheme.tail, IgusaPrimitiveChart.tail]
  | succ n ih =>
    change (models p hA P (n + 2)).point ≫ (step E p hA (n + 1)).hom.hom.hom.left ≫
      (IgusaOrdinaryScheme.tail E p hA n).hom.hom.hom.left = _
    rw [← Category.assoc, point_step p hA P (n + 1), Category.assoc, ih, ← Category.assoc,
      specSubstitution_comp]
    rfl

omit [CharP A p] in
private theorem iterate_eq_tail_comp_step (n : ℕ) :
    iterate E p hA (n + 1) = IgusaOrdinaryScheme.tail E p hA n ≫ step E p hA 0 := by
  induction n with
  | zero =>
    simp only [iterate, IgusaOrdinaryScheme.tail]
    exact (Category.comp_id (step E p hA 0)).trans (Category.id_comp (step E p hA 0)).symm
  | succ n ih => rw [iterate, ih, IgusaOrdinaryScheme.tail, Category.assoc]; rfl

/-- The full Verschiebung acts on the top formal point by the full kernel equation. -/
theorem point_full [W.IsElliptic] (n : ℕ) :
    (models p hA P (n + 1)).point ≫ (iterate E p hA (n + 1)).hom.hom.hom.left =
      specSubstitution (s := (towerV (W := W) p 0).subst
        (IgusaPrimitiveChart.tail (towerV (W := W) p) n))
        (by rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero'
            (constantCoeff_tail _ (constantCoeff_verschiebungSeries _ p) _),
          constantCoeff_verschiebungSeries, map_zero]) ≫ P.point := by
  rw [iterate_eq_tail_comp_step p hA]
  change (models p hA P (n + 1)).point ≫ (IgusaOrdinaryScheme.tail E p hA n).hom.hom.hom.left ≫
    (step E p hA 0).hom.hom.hom.left = _
  rw [← Category.assoc, point_tail p hA P, Category.assoc, point_step p hA P 0,
    ← Category.assoc, specSubstitution_comp]
  rfl

open Scheme.IdealSheafData

private theorem zero_ker_comap_point {E' : EllipticCurveGeom (Spec (.of A))}
    {W' : WeierstrassCurve A} (Q : PointedModel E' W') {s : A⟦X⟧}
    (hs : PowerSeries.constantCoeff s = 0) :
    E'.zero.ker.comap (specSubstitution hs ≫ Q.point) = idealOnSpec (Ideal.span {s}) := by
  have hp : IsPullback E'.zero (𝟙 _) Q.iso.hom W'.projModelZero :=
    IsPullback.of_vert_isIso ⟨by rw [Q.zero_eq, Category.id_comp]⟩
  rw [ker_eq_comap_of_isPullback _ hp, ← comap_comp, Category.assoc, PointedModel.point,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, ← WeierstrassCurve.zeroSectionDivisor_def]
  have h := W'.zeroSectionDivisor_pow_comap_subst_projModelFormalPoint
    (PowerSeries.HasSubst.of_constantCoeff_zero' hs) 1
  simpa only [pow_one] using h

/-- The smaller kernel ideal pulls back to the tail equation in the actual top formal point. -/
theorem smallerIdeal_comap_point [W.IsElliptic] (n : ℕ) :
    (IgusaPrimitiveDivisor.smallerIdeal E p hA n).comap (models p hA P (n + 1)).point =
      idealOnSpec (Ideal.span {IgusaPrimitiveChart.tail (towerV (W := W) p) n}) := by
  have := (twist E p hA 1).isClosedImmersion_zero
  rw [IgusaPrimitiveDivisor.smallerIdeal, ker_eq_comap_of_isPullback (twist E p hA 1).zero
    (GroupScheme.isPullback_kernel_left (IgusaOrdinaryScheme.tail E p hA n).hom),
    ← comap_comp, point_tail p hA P n]
  exact zero_ker_comap_point (models p hA P 1) _

/-- The full kernel ideal pulls back to the iterated Verschiebung equation in the actual top
formal point. -/
theorem fullIdeal_comap_point [W.IsElliptic] (n : ℕ) :
    (IgusaPrimitiveDivisor.fullIdeal E p hA n).comap (models p hA P (n + 1)).point =
      idealOnSpec (Ideal.span {((towerV (W := W) p 0).subst
        (IgusaPrimitiveChart.tail (towerV (W := W) p) n))}) := by
  have := E.isClosedImmersion_zero
  rw [IgusaPrimitiveDivisor.fullIdeal, ker_eq_comap_of_isPullback E.zero
    (GroupScheme.isPullback_kernel_left (iterate E p hA (n + 1)).hom), ← comap_comp,
    point_full p hA P n]
  exact zero_ker_comap_point P _

-- This is the evaluation on the Y-chart at the formal point [X : -1 : w(X)],
-- in the chart's normalization with Y-coordinate one.
private def formalYChartHom (U : WeierstrassCurve A) :
    U.toProjective.ChartRing 1 →ₐ[A] A⟦X⟧ :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![-PowerSeries.X, 1, -U.formalW]) <| fun _ hp ↦
    RingHom.mem_ker.mp <| Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · have h := (U.toProjective.equation_neg_one_iff_wEquation PowerSeries.X U.formalW).mpr
          U.formalW_wEquation
        have h' := (WeierstrassCurve.Projective.equation_smul _
          (isUnit_neg_one : IsUnit (-1 : A⟦X⟧))).mpr h
        simpa using (U.toProjective.equation_map_iff_aeval _).mp h'
      · simp) hp

private theorem formalYChartHom_mk_X (U : WeierstrassCurve A) (i : Fin 3) :
    formalYChartHom U (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      ![-PowerSeries.X, 1, -U.formalW] i := by
  rw [formalYChartHom, Ideal.Quotient.liftₐ_apply]
  exact MvPolynomial.aeval_X ![-PowerSeries.X, 1, -U.formalW] i

private theorem formalYChartHom_point (U : WeierstrassCurve A) :
    Spec.map (CommRingCat.ofHom (formalYChartHom U).toRingHom) ≫ U.chartι 1 =
      U.projModelFormalPoint := by
  rw [U.SpecMap_chartι, U.projModelFormalPoint_def,
    WeierstrassCurve.projModelPoint_eq_projModelPoint_iff]
  refine ⟨by ext; simp, -1, funext fun i ↦ ?_⟩
  fin_cases i <;> simp [formalYChartHom_mk_X]

/-- Over a complete DVR, a transverse supersingular Weierstrass family identifies the actual
residual Igusa divisor with the Eisenstein chart. The displayed isomorphism sends the formal
coordinate to the projective parameter `-X / Y`. -/
theorem exists_weierstrass_residual_chart_iso
    [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [W.IsElliptic]
    [CharP (IsLocalRing.ResidueField A) p]
    (hs : (W.map (IsLocalRing.residue A)).IsSupersingular p)
    (hHasse : Irreducible
      (PowerSeries.coeff (p - 1) (WeierstrassCurve.formalGroup W).invariantDifferential)) (n : ℕ) :
    ∃ e : Spec (.of (ChartRing (primitive (towerV (W := W) p) n))) ≅
        (IgusaPrimitiveDivisor.primitiveIdeal E p hA n).subscheme,
      e.hom ≫ (IgusaPrimitiveDivisor.primitiveIdeal E p hA n).subschemeι =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {primitive (towerV (W := W) p) n}))) ≫
          (models p hA P (n + 1)).point := by
  let V := towerV (W := W) p
  let U := twistEquation p W (n + 1)
  let M := models p hA P (n + 1)
  let j := U.chartι 1 ≫ M.iso.inv
  have hj : Spec.map (CommRingCat.ofHom (formalYChartHom U).toRingHom) ≫ j = M.point := by
    rw [← Category.assoc, formalYChartHom_point]
    rfl
  have hov : (Spec.map (CommRingCat.ofHom (formalYChartHom U).toRingHom) ≫ j) ≫
      (twist E p hA (n + 1)).structureMap =
        Spec.map (CommRingCat.ofHom (algebraMap A A⟦X⟧)) := hj.symm ▸ M.point_over
  have hF := fullIdeal_comap_point p hA P n
  have hT := smallerIdeal_comap_point p hA P n
  have hH : (WeierstrassCurve.formalGroup W |>.map (IsLocalRing.residue A)).height p = 2 := by
    rw [← W.map_formalGroup (IsLocalRing.residue A)]
    exact ((W.map (IsLocalRing.residue A)).isSupersingular_iff_height_formalGroup_eq_two).mp hs
  have hlinear : Irreducible (PowerSeries.coeff 1 (V 0)) := by
    dsimp only [V]
    rw [coeff_one_verschiebungSeries_zero,
      W.coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential (Fact.out : p.Prime)]
    exact hHasse
  have hgen : (formalYChartHom U) (-(Ideal.Quotient.mk _ (MvPolynomial.X 0))) = PowerSeries.X := by
    rw [map_neg, formalYChartHom_mk_X]
    exact neg_neg _
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (U.chartι 1 ≫ M.iso.inv))
  obtain ⟨e, he⟩ := exists_igusa_residual_chart_iso E p hA V
    (constantCoeff_verschiebungSeries (WeierstrassCurve.formalGroup W) p)
    (residue_order_verschiebungSeries (WeierstrassCurve.formalGroup W) p hH) hlinear n
    j (formalYChartHom U).toRingHom hov (hj.symm ▸ hF) (hj.symm ▸ hT) _ hgen
  exact ⟨e, by rw [he, hj]⟩

end Tower

end
end IgusaPrimitiveChart
