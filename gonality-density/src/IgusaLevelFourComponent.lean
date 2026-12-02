import IgusaLevelFourParameter
import IgusaSectionSevenBounds
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Luroth

/-! # The connected level-four component reached by the rational Legendre family -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaFullLevelUniversal IgusaPrincipalMass
namespace IgusaLevelFour
noncomputable section

/-- An F-point landing at a closed point of a locally finite type scheme over an
algebraically closed field factors through the corresponding K-point. -/
private theorem factors_closed {K F : Type} [Field K] [IsAlgClosed K] [Field F] {Y : Scheme}
    (m : Y ⟶ Spec (.of K)) [LocallyOfFiniteType m] (f : Spec (.of F) ⟶ Y)
    (hx : IsClosed ({f (closedPoint F)} : Set Y)) :
    f = (f ≫ m) ≫ pointOfClosedPoint m _ hx := by
  let x := f (closedPoint F)
  let a : Y.residueField x ⟶ CommRingCat.of F := (Scheme.SpecToEquivOfField F Y f).2
  have he : Spec.map a ≫ Y.fromSpecResidueField x = f := (Scheme.SpecToEquivOfField F Y).symm_apply_apply f
  have hi : Y.fromSpecResidueField x ≫ m ≫ pointOfClosedPoint m x hx = Y.fromSpecResidueField x := by
    rw [← Category.assoc, ← SpecMap_residueFieldIsoBase_inv m x hx, pointOfClosedPoint, ← Category.assoc,
      ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  calc
    f = Spec.map a ≫ Y.fromSpecResidueField x := he.symm
    _ = Spec.map a ≫ Y.fromSpecResidueField x ≫ m ≫ pointOfClosedPoint m x hx := congrArg (Spec.map a ≫ ·) hi.symm
    _ = (f ≫ m) ≫ pointOfClosedPoint m x hx := by
      simpa only [Category.assoc] using congrArg (fun z : Spec (.of F) ⟶ Y => (z ≫ m) ≫ pointOfClosedPoint m x hx) he

/-- A nonconstant global function detects dominance of a rational point over K(t)
on an integral curve. -/
theorem dominant_of_transcendental_section {K : Type} [Field K] [IsAlgClosed K] {Y : Scheme} [IsIntegral Y]
    (m : Y ⟶ Spec (.of K)) [LocallyOfFiniteType m] (hd : topologicalKrullDim Y ≤ 1)
    (f : Spec (.of (RatFunc K)) ⟶ Y) (hf : f ≫ m = Spec.map (CommRingCat.ofHom (algebraMap K (RatFunc K))))
    (z : Γ(Y,⊤)) (ht : Transcendental K ((Scheme.ΓSpecIso (.of (RatFunc K))).hom (f.appTop z))) :
    IsDominant f := by
  apply isDominant_iff_genericPoint_eq.mpr
  rw [Subsingleton.elim (genericPoint (Spec (.of (RatFunc K)))) (closedPoint (RatFunc K))]
  by_contra hn
  have hc := Scheme.isClosed_singleton_of_ne_genericPoint hd hn
  let s := pointOfClosedPoint m _ hc
  have he : f = Spec.map (CommRingCat.ofHom (algebraMap K (RatFunc K))) ≫ s := (factors_closed m f hc).trans (congrArg (· ≫ s) hf)
  apply ht
  let b : K := (Scheme.ΓSpecIso (.of K)).hom (s.appTop z)
  have heval : (Scheme.ΓSpecIso (.of (RatFunc K))).hom (f.appTop z) = algebraMap K (RatFunc K) b := by
    rw [he]
    exact congrArg (fun q : Γ(Spec (.of K),⊤) ⟶ CommRingCat.of (RatFunc K) => q (s.appTop z))
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K (RatFunc K))))
  rw [heval]
  exact isAlgebraic_algebraMap _

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]

private abbrev F := RatFunc K
private abbrev s := Spec.map (CommRingCat.ofHom (algebraMap K (F K)))
private abbrev W := scaledLegendre 1 (conicParameter K)
private abbrev model := EllObj.mk (Spec (.of (F K))) (s K) (W K).toEllipticCurveGeom
private abbrev mark := (conic_fullLevel K).some

/-- The actual map from the generic point of the rational parameter line to full level four. -/
def conicClassifyingMap : Spec (.of (F K)) ⟶ fullLevelScheme K 4 :=
  classifyFullLevel (X := model K) (mark K)

omit [IsAlgClosed K] in
private theorem four_ne : (4 : K) ≠ 0 := by
  simpa only [show (2 : K)^2 = 4 by norm_num] using pow_ne_zero 2 (NeZero.ne (2 : K))

private abbrev i := componentInclusion K 4 (four_ne K) (by decide) (conicClassifyingMap K (closedPoint (F K)))
abbrev conicComponent := component K 4 (four_ne K) (by decide) (conicClassifyingMap K (closedPoint (F K)))

/-- The classifying map factors through the component of its image. -/
def conicComponentMap : Spec (.of (F K)) ⟶ conicComponent K :=
  IsOpenImmersion.lift (i K) (conicClassifyingMap K) (by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y (closedPoint (F K))]
    let x := conicClassifyingMap K (closedPoint (F K))
    have h : x ∈ (componentOpen K 4 (four_ne K) (by decide) x : Set _) := by
      rw [componentOpen_coe]
      exact mem_connectedComponent
    exact ⟨⟨x,h⟩,rfl⟩)

theorem conicComponentMap_comp : conicComponentMap K ≫ i K = conicClassifyingMap K := IsOpenImmersion.lift_fac _ _ _

private abbrev m : fullLevelScheme K 4 ⟶ Spec (.of K) := (fullLevelSchemeOver K 4 (four_ne K) (by decide)).hom

theorem conicComponentMap_over : conicComponentMap K ≫ (i K ≫ m K) = s K := by
  rw [← Category.assoc, conicComponentMap_comp]
  exact classifyFullLevel_comp_structure (K := K) (N := 4) (four_ne K) (by decide) (X := model K) (mark K)

theorem conicComponentMap_dominant : IsDominant (conicComponentMap K) := by
  let q := i K ≫ m K
  let _ : LocallyOfFiniteType q := (component_finiteType_quasiSeparated K 4 (four_ne K) (by decide) _).1
  let _ : SmoothOfRelativeDimension 1 q := component_smooth K 4 (four_ne K) (by decide) _
  have hd : topologicalKrullDim (conicComponent K) ≤ 1 := by
    exact_mod_cast (topologicalKrullDim_eq_of_smoothOfRelativeDimension q).le
  let U := universalFamily K 4 (four_ne K) (by decide)
  apply dominant_of_transcendental_section q hd (conicComponentMap K) (conicComponentMap_over K) ((i K).appTop U.curve.j)
  obtain ⟨g,⟨hg,_⟩,_⟩ := existsUnique_universalFamily K 4 (four_ne K) (by decide) (X := model K) (mark K)
  have h : (conicClassifyingMap K).appTop U.curve.j = (W K).toEllipticCurveGeom.j := by
    have hj : g.base.appTop U.curve.j = (W K).toEllipticCurveGeom.j := EllipticCurveGeom.appTop_j_of_isPullback g.isPullback g.zero_total
    exact (congrArg (fun q : Spec (.of (F K)) ⟶ fullLevelScheme K 4 => q.appTop U.curve.j) hg).symm.trans hj
  have hc := congrArg (fun f : Spec (.of (F K)) ⟶ fullLevelScheme K 4 => f.appTop U.curve.j) (conicComponentMap_comp K)
  change (conicComponentMap K).appTop ((i K).appTop U.curve.j) = _ at hc
  rw [hc,h,WeierstrassCurve.j_toEllipticCurveGeom]
  simpa only [Iso.inv_hom_id_apply] using (conic_j_transcendental K)

instance conicComponentOver : (conicComponent K).Over (Spec (.of K)) := ⟨i K ≫ m K⟩

/-- The selected component has rational function field over K. The nonconstant
classifying family embeds its function field in K(t); Lüroth identifies the image. -/
def conicComponentRational : (conicComponent K).functionField ≃ₐ[K] RatFunc K := by
  let Z := Spec (.of (F K))
  let _ : Z.Over (Spec (.of K)) := ⟨s K⟩
  let f := conicComponentMap K
  let _ : f.IsOver (Spec (.of K)) := ⟨conicComponentMap_over K⟩
  let _ : IsDominant f := conicComponentMap_dominant K
  let e := Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion (k := K) (R := F K) (Y := Z) (𝟙 Z) (by exact Category.id_comp _) (F K)
  let a := e.toAlgHom.comp (f.functionFieldAlgHom K)
  have hc : IsFunctionField K (conicComponent K).functionField := by
    let q := i K ≫ m K
    let _ : LocallyOfFiniteType (conicComponent K ↘ Spec (.of K)) := (component_finiteType_quasiSeparated K 4 (four_ne K) (by decide) _).1
    let _ : SmoothOfRelativeDimension 1 q := component_smooth K 4 (four_ne K) (by decide) _
    apply (isFunctionField_functionField_iff K).mpr
    exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension q
  have hn : a.fieldRange ≠ ⊥ := by
    obtain ⟨z,hz⟩ := hc.exists_transcendental
    intro h
    have hm : a z ∈ a.fieldRange := ⟨z,rfl⟩
    rw [h, IntermediateField.mem_bot] at hm
    obtain ⟨b,hb⟩ := hm
    have H : algebraMap K (conicComponent K).functionField b = z :=
      a.injective ((a.commutes b).trans hb)
    exact hz (H ▸ isAlgebraic_algebraMap b)
  exact (AlgEquiv.ofInjectiveField a).trans (RatFunc.Luroth.algEquiv hn).symm

theorem conicComponent_gonality : gonality K (conicComponent K).functionField = 1 :=
  (conicComponentRational K).gonality_eq.trans gonality_ratFunc


/-- A marked tower with its tame point on the parametrized component has rational base. -/
def rationalBaseOfMem {p : ℕ} (T : IgusaMarkedTower.Mark K p 4)
    (hy : T.point ∈ connectedComponent (conicClassifyingMap K (closedPoint (F K)))) :
    T.base.functionField ≃ₐ[K] RatFunc K := by
  let x := conicClassifyingMap K (closedPoint (F K))
  have hr : Set.range T.inclusion = Set.range (i K) := by
    change Set.range (componentOpen K 4 T.tame T.fine T.point).ι = Set.range (componentOpen K 4 (four_ne K) (by decide) x).ι
    simp only [Scheme.Opens.range_ι, componentOpen_coe]
    exact (connectedComponent_eq hy).symm
  let e := IsOpenImmersion.isoOfRangeEq T.inclusion (i K) hr
  have he : e.inv ≫ T.inclusion = i K := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  let _ : e.inv.IsOver (Spec (.of K)) := ⟨by
    change e.inv ≫ T.inclusion ≫ m K = i K ≫ m K
    rw [← Category.assoc, he]⟩
  let a : T.base.functionField ≃ₐ[K] (conicComponent K).functionField :=
    { __ := e.inv.functionFieldEquiv, commutes' := e.inv.functionFieldMap_algebraMap K }
  exact a.trans (conicComponentRational K)

/-- On this component the sole remaining numerical input for Proposition 7.6(a) at
level four is the lower bound of 2(p−1) supersingular centers. -/
theorem levelFour_gonality_of_count {p : ℕ} [Fact p.Prime] [CharP K p] (T : IgusaMarkedTower.Mark K p 4)
    (hy : T.point ∈ connectedComponent (conicClassifyingMap K (closedPoint (F K))))
    (hmass : 2*(p-1) ≤ T.supersingularCount) (n : ℕ) :
    gonality K (T.positive n).functionField = (p^(n+1)).totient := by
  have hb : gonality K T.base.functionField = 1 := (rationalBaseOfMem K T hy).gonality_eq.trans gonality_ratFunc
  have he := T.gonality_eq_of_mass (by simpa only [hb,mul_one] using hmass) n
  simpa only [hb,mul_one] using he


end
end IgusaLevelFour
