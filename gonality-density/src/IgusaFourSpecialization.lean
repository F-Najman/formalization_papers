import IgusaLevelFourComponent
import IgusaFourSpecializationChart
import IgusaFourSpecializationExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Supersingular

/-! # Specializing the same generic full level-four marking on the Legendre chart -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrincipalMass IgusaFullLevelUniversal

namespace IgusaLevelFour
noncomputable section

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]

omit [IsAlgClosed K] in
private theorem four_ne_zero : (4 : K) ≠ 0 := by
  simpa only [show (2 : K)^2 = 4 by norm_num] using pow_ne_zero 2 (NeZero.ne (2 : K))

private abbrev baseMap (A : Type) [CommRing A] [Algebra K A] : Spec (.of A) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

private abbrev weierstrassFamily {A : Type} [CommRing A] [Algebra K A]
    (W : WeierstrassCurve A) [W.IsElliptic] : EllObj (Spec (.of K)) :=
  EllObj.mk (Spec (.of A)) (baseMap K A) W.toEllipticCurveGeom

/-- Legendre elliptic family on the smooth affine conic parameter chart. -/
abbrev conicOpenFamily : EllObj (Spec (.of K)) :=
  weierstrassFamily K (scaledLegendre 1 (conicOpenParameter K))

omit [IsAlgClosed K] in
/-- The basis scheme of this global Legendre family is finite étale over its chart. -/
theorem conicOpen_marking_finite_etale :
    IsFinite ((conicOpenFamily K).drinfeldBasisScheme 4).hom ∧
      Etale ((conicOpenFamily K).drinfeldBasisScheme 4).hom :=
  marking_finite_etale 4 (by simpa using four_ne_zero K) (conicOpenFamily K)

private def weierstrassHom {A F : Type} [CommRing A] [CommRing F] [Algebra K A] [Algebra K F]
    (φ : A →ₐ[K] F) (W : WeierstrassCurve A) (V : WeierstrassCurve F)
    [W.IsElliptic] [V.IsElliptic] (h : W.map φ.toRingHom = V) :
    weierstrassFamily K V ⟶ weierstrassFamily K W := by
  subst V
  exact
    { base := Spec.map (CommRingCat.ofHom φ.toRingHom)
      base_structureMap := by
        change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ baseMap K A = baseMap K F
        rw [baseMap, baseMap, ← Spec.map_comp]
        congr 1
        exact CommRingCat.hom_ext (RingHom.ext φ.commutes)
      total := (WeierstrassCurve.toEllipticCurveGeomIso (W.map φ.toRingHom)).hom ≫
        W.projModelBaseChange φ.toRingHom ≫ W.toEllipticCurveGeomIso.inv
      isPullback := W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ.toRingHom
      zero_total := W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ.toRingHom }

omit [IsAlgClosed K] [NeZero (2 : K)] in
private theorem weierstrassHom_base {A F : Type} [CommRing A] [CommRing F]
    [Algebra K A] [Algebra K F] (φ : A →ₐ[K] F) (W : WeierstrassCurve A)
    (V : WeierstrassCurve F) [W.IsElliptic] [V.IsElliptic] (h : W.map φ.toRingHom = V) :
    (weierstrassHom K φ W V h).base = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  subst V
  rfl

private def genericAlgHom : ConicOpenRing K →ₐ[K] RatFunc K where
  toRingHom := conicOpenToRatFunc K
  commutes' a := by
    change conicOpenToRatFunc K (algebraMap K (ConicOpenRing K) a) = algebraMap K (RatFunc K) a
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) (ConicOpenRing K)]
    simp only [Polynomial.algebraMap_eq, conicOpenToRatFunc_algebraMap, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]

private abbrev genericFamily := weierstrassFamily K (scaledLegendre 1 (conicParameter K))

private def genericHom : genericFamily K ⟶ conicOpenFamily K :=
  weierstrassHom K (genericAlgHom K) _ _ (by
    simp only [map_scaledLegendre, map_one, genericAlgHom, conicOpenToRatFunc_parameter])

omit [IsAlgClosed K] in
private theorem genericHom_base :
    (genericHom K).base = Spec.map (CommRingCat.ofHom (conicOpenToRatFunc K)) := by
  exact weierstrassHom_base K _ _ _ _

private abbrev P := ModuliProblem.gamma (Spec (.of K)) 4

private theorem conicOpen_mark_lift :
    ∃ β : (P K).obj (op (conicOpenFamily K)),
      (P K).map (genericHom K).op β = (conic_fullLevel K).some := by
  apply exists_marking_extension (A := ConicOpenRing K) (F := RatFunc K) rfl rfl (genericHom K)
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using genericHom_base K

/-- Global full level-four marking extending the fixed generic basis used in
`conicClassifyingMap`. -/
def conicOpenMark : (P K).obj (op (conicOpenFamily K)) :=
  (conicOpen_mark_lift K).choose

theorem conicOpenMark_generic :
    (P K).map (genericHom K).op (conicOpenMark K) = (conic_fullLevel K).some :=
  (conicOpen_mark_lift K).choose_spec

/-- The actual global classifying morphism on the smooth affine conic chart. -/
def conicOpenClassifyingMap : Spec (.of (ConicOpenRing K)) ⟶ fullLevelScheme K 4 :=
  classifyFullLevel (conicOpenMark K)

/-- The global classifying morphism restricts to the fixed, previously defined
generic classifying morphism. -/
theorem conicOpenClassifyingMap_generic :
    Spec.map (CommRingCat.ofHom (conicOpenToRatFunc K)) ≫ conicOpenClassifyingMap K =
      conicClassifyingMap K := by
  unfold conicOpenClassifyingMap conicClassifyingMap
  rw [← genericHom_base K, ← classifyFullLevel_map, conicOpenMark_generic]

theorem conicOpenClassifyingMap_over :
    conicOpenClassifyingMap K ≫ (fullLevelSchemeOver K 4 (four_ne_zero K) (by decide)).hom =
      baseMap K (ConicOpenRing K) :=
  classifyFullLevel_comp_structure (K := K) (N := 4) (by simpa using four_ne_zero K)
    (by decide) (conicOpenMark K)

/-- The whole affine chart maps into the connected component of the fixed generic
marking. -/
theorem conicOpenClassifyingMap_mem_component (x : Spec (.of (ConicOpenRing K))) :
    conicOpenClassifyingMap K x ∈ connectedComponent (conicClassifyingMap K (closedPoint (RatFunc K))) := by
  apply (isPreconnected_range (conicOpenClassifyingMap K).continuous).subset_connectedComponent
  · let η := Spec.map (CommRingCat.ofHom (conicOpenToRatFunc K))
    refine ⟨η (closedPoint (RatFunc K)), ?_⟩
    exact congrArg (fun f : Spec (.of (RatFunc K)) ⟶ fullLevelScheme K 4 ↦
      f (closedPoint (RatFunc K))) (conicOpenClassifyingMap_generic K)
  · exact ⟨x, rfl⟩


theorem conicOpenClassifyingMap_appTop_j :
    (Scheme.ΓSpecIso (.of (ConicOpenRing K))).hom ((conicOpenClassifyingMap K).appTop
      (universalFamily K 4 (four_ne_zero K) (by decide)).curve.j) =
        (scaledLegendre 1 (conicOpenParameter K)).j := by
  let U := universalFamily K 4 (four_ne_zero K) (by decide)
  obtain ⟨g, ⟨hg, _⟩, _⟩ :=
    existsUnique_universalFamily K 4 (four_ne_zero K) (by decide) (conicOpenMark K)
  change g.base = conicOpenClassifyingMap K at hg
  have h := EllipticCurveGeom.appTop_j_of_isPullback g.isPullback g.zero_total
  have hh := congrArg (fun q : Spec (.of (ConicOpenRing K)) ⟶ fullLevelScheme K 4 ↦
    q.appTop U.curve.j) hg
  have h' : (conicOpenClassifyingMap K).appTop U.curve.j =
      (scaledLegendre 1 (conicOpenParameter K)).toEllipticCurveGeom.j := hh.symm.trans h
  change (Scheme.ΓSpecIso (.of (ConicOpenRing K))).hom
    ((conicOpenClassifyingMap K).appTop U.curve.j) = _
  rw [h', WeierstrassCurve.j_toEllipticCurveGeom]
  exact Iso.inv_hom_id_apply _ _

/-- The specialization of the Legendre equation at a rational point of the chart. -/
abbrev conicOpenSpecialEquation (f : ConicOpenRing K →ₐ[K] K) : WeierstrassCurve K :=
  scaledLegendre 1 (f (conicOpenParameter K))

omit [IsAlgClosed K] [NeZero (2 : K)] in
private theorem conicOpenSpecialEquation_eq (f : ConicOpenRing K →ₐ[K] K) :
    (scaledLegendre 1 (conicOpenParameter K)).map f.toRingHom = conicOpenSpecialEquation K f := by
  rw [map_scaledLegendre, map_one]
  rfl

instance ellipticConicOpenSpecialEquation (f : ConicOpenRing K →ₐ[K] K) :
    (conicOpenSpecialEquation K f).IsElliptic :=
  conicOpenSpecialEquation_eq K f ▸ inferInstanceAs
    (((scaledLegendre 1 (conicOpenParameter K)).map f.toRingHom).IsElliptic)

private abbrev fieldFamily (W : WeierstrassCurve K) [W.IsElliptic] : EllObj (Spec (.of K)) :=
  EllObj.mk (Spec (.of K)) (𝟙 _) W.toEllipticCurveGeom

private def toWeierstrassFamily (W : WeierstrassCurve K) [W.IsElliptic] :
    fieldFamily K W ⟶ weierstrassFamily K W where
  base := 𝟙 _
  base_structureMap := by
    change 𝟙 _ ≫ baseMap K K = 𝟙 _
    simp [baseMap, Algebra.algebraMap_self]
  total := 𝟙 _
  isPullback := IsPullback.of_id_fst
  zero_total := by simp

/-- The explicit Legendre equation is the pullback of the chart family at its rational point. -/
def conicOpenSpecialization (f : ConicOpenRing K →ₐ[K] K) :
    fieldFamily K (conicOpenSpecialEquation K f) ⟶ conicOpenFamily K :=
  toWeierstrassFamily K _ ≫
    weierstrassHom K f _ _ (conicOpenSpecialEquation_eq K f)

omit [IsAlgClosed K] in
theorem conicOpenSpecialization_base (f : ConicOpenRing K →ₐ[K] K) :
    (conicOpenSpecialization K f).base = Spec.map (CommRingCat.ofHom f.toRingHom) := by
  rw [conicOpenSpecialization, EllObj.comp_base, weierstrassHom_base]
  exact Category.id_comp _

/-- Pull back the fixed global marking to the actual specialized elliptic curve. -/
def conicOpenSpecialMark (f : ConicOpenRing K →ₐ[K] K) :
    (P K).obj (op (fieldFamily K (conicOpenSpecialEquation K f))) :=
  (P K).map (conicOpenSpecialization K f).op (conicOpenMark K)

theorem conicOpenSpecialMark_classifies (f : ConicOpenRing K →ₐ[K] K) :
    classifyFullLevel (conicOpenSpecialMark K f) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ conicOpenClassifyingMap K := by
  unfold conicOpenSpecialMark conicOpenClassifyingMap
  rw [classifyFullLevel_map, conicOpenSpecialization_base]

/-- The modular point of a rational chart parameter is supersingular precisely when
its explicit Legendre equation is supersingular. -/
theorem conicOpenClassifyingMap_supersingular_iff {p : ℕ} (hp : p ≠ 0)
    (f : ConicOpenRing K →ₐ[K] K) :
    (∃ (s : SupersingularModel K p) (α : IgusaMarkedTower.MarkingOf 4 s),
      classifyFullLevel α (closedPoint K) =
        conicOpenClassifyingMap K ((Spec.map (CommRingCat.ofHom f.toRingHom)) (closedPoint K))) ↔
      (conicOpenSpecialEquation K f).IsSupersingular p := by
  let W := conicOpenSpecialEquation K f
  let β := conicOpenSpecialMark K f
  have hh : classifyFullLevel β (closedPoint K) =
      conicOpenClassifyingMap K ((Spec.map (CommRingCat.ofHom f.toRingHom)) (closedPoint K)) :=
    congrArg (fun g : Spec (.of K) ⟶ fullLevelScheme K 4 ↦ g (closedPoint K))
      (conicOpenSpecialMark_classifies K f)
  constructor
  · rintro ⟨s, α, hα⟩
    let m := (fullLevelSchemeOver K 4 (four_ne_zero K) (by decide)).hom
    have hsmooth : SmoothOfRelativeDimension 1 m :=
      fullLevelScheme_smooth (K := K) (N := 4) (by simpa using four_ne_zero K) (by decide)
    have hm : LocallyOfFiniteType m := inferInstance
    have hαm : classifyFullLevel α ≫ m = 𝟙 _ :=
      classifyFullLevel_comp_structure (K := K) (N := 4) (by simpa using four_ne_zero K) (by decide) α
    have hβm : classifyFullLevel β ≫ m = 𝟙 _ :=
      classifyFullLevel_comp_structure (K := K) (N := 4) (by simpa using four_ne_zero K) (by decide) β
    have hpoints := ext_of_apply_closedPoint_eq m hαm hβm (hα.trans hh.symm)
    obtain ⟨g, hg, _⟩ := (classifyFullLevel_eq_iff (K := K) (N := 4)
      (by simpa using four_ne_zero K) (by decide) rfl rfl α β (𝟙 _)).mp
      (hpoints.trans (Category.id_comp _).symm)
    have hself : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _ := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    have hb : g.base = Spec.map (CommRingCat.ofHom (algebraMap K K)) := hg.trans hself.symm
    have hpb : IsPullback g.total s.equation.toEllipticCurveGeom.structureMap
        W.toEllipticCurveGeom.structureMap
          (Spec.map (CommRingCat.ofHom (algebraMap K K))) :=
      hb ▸ g.isPullback
    have hz : s.equation.toEllipticCurveGeom.zero ≫ g.total =
        Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ W.toEllipticCurveGeom.zero :=
      g.zero_total.trans (congrArg (· ≫ W.toEllipticCurveGeom.zero) hb)
    apply (WeierstrassCurve.isSupersingular_toEllipticCurveGeom_iff W hp).mp
    apply (EllipticCurveGeom.isSupersingular_iff_of_isPullback hpb hz hp).mpr
    exact (EllipticCurveGeom.isSupersingular_iff_of_isAlgClosed hp).mp
      ((WeierstrassCurve.isSupersingular_toEllipticCurveGeom_iff s.equation hp).mpr s.supersingular)
  · intro hs
    exact ⟨⟨W, inferInstance, hs⟩, β, hh⟩

#print axioms conicOpenClassifyingMap_appTop_j
#print axioms conicOpenSpecialMark_classifies
#print axioms conicOpenClassifyingMap_supersingular_iff

#print axioms conicOpen_marking_finite_etale
#print axioms conicOpenMark_generic
#print axioms conicOpenClassifyingMap_generic
#print axioms conicOpenClassifyingMap_mem_component

end
end IgusaLevelFour
