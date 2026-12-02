import PaperStatement
import SporadicCompactification
import Paper63DensityUpper
import SectionFiveExtension
import SectionFiveForgetfulOpen
import YOneGeometricJFiber
import Theorem12CongruenceIndex
import TauCeti.AlgebraicGeometry.Curves.Smooth

/-!
# Comparing the statement definitions with the library

The definitions of `PaperStatement` agree with those of the library: `δ`, gonality and sporadic
points by definition, `D_Γ` by a short computation, and `Y₁(N)` with the scheme
`NajmanSupersingular.YOneModel.geometricCurve N ℚ`. Every smooth proper geometrically integral
curve over `ℚ` containing a scheme `U` as an open subscheme has the same closed points of each
degree as `U`, up to finitely many, so finiteness of closed points of a given degree, sporadicity
and the minimum density degree do not depend on the curve.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MatrixGroups

namespace GonalityDelta

theorem pointsOfDegree_eq {k : Type} [Field k] {C : Scheme.{0}} (f : C ⟶ Spec (.of k)) (d : ℕ) :
    pointsOfDegree f d = SporadicLifts.pointsOfDegree f d := rfl

theorem minimumDensityDegree_eq {k : Type} [Field k] {C : Scheme.{0}} (f : C ⟶ Spec (.of k)) :
    minimumDensityDegree f = Paper63.minimumDensityDegree f := rfl

theorem isSporadic_iff {k : Type} [Field k] {C : Scheme.{0}} (f : C ⟶ Spec (.of k)) (x : C) :
    IsSporadic f x ↔ SporadicLifts.IsSporadic f x := Iff.rfl

theorem index_eq_modularIndex (Γ : Subgroup SL(2, ℤ)) : index Γ = Theorem12.modularIndex Γ := by
  unfold index Theorem12.modularIndex
  rw [Subgroup.index_map, QuotientGroup.ker_mk',
    MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective _), Subgroup.index_top,
    mul_one, Theorem12.center_int_eq_signs]

section Curves

theorem curve_isIntegral {X : Scheme.{0}} (s : X ⟶ Spec (.of ℚ)) [GeometricallyIntegral s] :
    IsIntegral X :=
  GeometricallyIntegral.isIntegral_of_subsingleton s

theorem curve_dim {X : Scheme.{0}} (s : X ⟶ Spec (.of ℚ)) [IsProper s]
    [SmoothOfRelativeDimension 1 s] [GeometricallyIntegral s] : topologicalKrullDim X = 1 := by
  let : X.Over (Spec (.of ℚ)) := ⟨s⟩
  have := curve_isIntegral s
  have : IsProper (X ↘ Spec (.of ℚ)) := ‹IsProper s›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℚ)) := ‹SmoothOfRelativeDimension 1 s›
  have := Scheme.IsCurveOver.of_smooth ℚ X
  exact Scheme.IsCurveOver.topologicalKrullDim_eq_one ℚ

theorem curve_noetherianSpace {X : Scheme.{0}} (s : X ⟶ Spec (.of ℚ)) [IsProper s] :
    TopologicalSpace.NoetherianSpace X := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian s }
  infer_instance

/-- The complement of a nonempty open subscheme of a curve is finite. -/
theorem curve_finite_boundary {U X : Scheme.{0}} [Nonempty U] (s : X ⟶ Spec (.of ℚ)) [IsProper s]
    [SmoothOfRelativeDimension 1 s] [GeometricallyIntegral s] (i : U ⟶ X) [IsOpenImmersion i] :
    (Set.range i)ᶜ.Finite := by
  have := curve_isIntegral s
  have := curve_noetherianSpace s
  have : IsDominant i := i.isDominant_of_isOpenMap i.isOpenEmbedding.isOpenMap
  exact SporadicCompactification.finite_boundary_of_dense_open_curve i (curve_dim s).le

end Curves

section Compactifications

variable {U X : Scheme.{0}} [Nonempty U] (u : U ⟶ Spec (.of ℚ))
  (s : X ⟶ Spec (.of ℚ)) [IsProper s] [SmoothOfRelativeDimension 1 s] [GeometricallyIntegral s]
  (i : U ⟶ X) [IsOpenImmersion i]

theorem finite_iff_open (hi : i ≫ s = u) (P : ℕ → Prop) :
    {y : X | IsClosed ({y} : Set X) ∧ P (s.residueDegree y)}.Finite ↔
      {x : U | IsClosed ({x} : Set U) ∧ P (u.residueDegree x)}.Finite := by
  have := LocallyOfFiniteType.jacobsonSpace s
  rw [SporadicCompactification.finite_closedPoints_degree_iff s i (curve_finite_boundary s i) P, hi]

theorem isSporadic_iff_open (hi : i ≫ s = u) (x : U) : IsSporadic s (i x) ↔ IsSporadic u x := by
  have := LocallyOfFiniteType.jacobsonSpace s
  have h := SporadicCompactification.isSporadic_openImmersion_iff s i
    (curve_finite_boundary s i) x
  rw [hi] at h
  exact h.symm

/-- A degreewise lower bound on the open subscheme gives a lower bound for `δ`. -/
theorem le_minimumDensityDegree_of_open (hi : i ≫ s = u) {b : ℚ}
    (h : ∀ d : ℕ, (pointsOfDegree u d).Infinite → b ≤ d) : b ≤ minimumDensityDegree s := by
  have hl := (Paper63.isLeast_minimumDensityDegree s).1.2
  apply h
  intro hfin
  exact hl ((finite_iff_open u s i hi (· = Paper63.minimumDensityDegree s)).mpr hfin)

end Compactifications

theorem iso_hom_inv_apply {X Y : Scheme.{0}} (e : X ≅ Y) (z : Y) : e.hom (e.inv z) = z := by
  rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
  rfl

/-! ### `Y₁(N)` and the library's models of `X₁(N)` -/

section YOne

open NajmanSupersingular.YOneModel RationalYOneCompactification SporadicIsogenyDescent

variable (N : ℕ) [NeZero N]

/-- `Y₁(N)` is the library's `geometricCurve N ℚ`. -/
theorem Y1_eq : Y1 N = geometricCurve N ℚ := rfl

/-- The library's isomorphism of `Y₁(N)` with `Spec ℚ ×_ℤ Y₁(N)_ℤ`. -/
noncomputable abbrev Y1Iso : Y1 N ≅ rationalYOne N := productIso N (baseField ℚ)

theorem Y1Iso_hom_comp : (Y1Iso N).hom ≫ rationalStructureMap N = Y1.toSpec N :=
  productIso_hom_fst N ℚ

theorem Y1_nonempty (hN : 4 ≤ N) : Nonempty (Y1 N) := by
  have := SectionFive.rationalOpenIntegral N hN
  exact Nonempty.map (Y1Iso N).inv inferInstance

/-- The open immersion of `Y₁(N)` into the library's curve `X₁(N)` (`SectionFive.curve`). -/
noncomputable abbrev Y1ToCurve (hN : 4 ≤ N) : Y1 N ⟶ SectionFive.curve N hN :=
  (Y1Iso N).hom ≫ SectionFive.inclusion N hN

instance (hN : 4 ≤ N) : IsOpenImmersion (Y1ToCurve N hN) := by
  have := SectionFive.rationalOpenIntegral N hN
  unfold Y1ToCurve
  infer_instance

theorem Y1ToCurve_comp (hN : 4 ≤ N) :
    Y1ToCurve N hN ≫ (SectionFive.curve N hN ↘ Spec (.of ℚ)) = Y1.toSpec N := by
  have := SectionFive.rationalOpenIntegral N hN
  rw [Category.assoc, SectionFive.inclusion, openToNormalizedCurve_comp, Y1Iso_hom_comp]

theorem Y1ToCurve_finite_boundary (hN : 4 ≤ N) : (Set.range (Y1ToCurve N hN))ᶜ.Finite := by
  have := SectionFive.rationalOpenIntegral N hN
  have hs : Function.Surjective (Y1Iso N).hom := (Y1Iso N).hom.homeomorph.surjective
  have h : Set.range (Y1ToCurve N hN) = Set.range (SectionFive.inclusion N hN) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr hs,
      Set.image_univ]
  rw [h]
  exact normalizedCurve_finite_boundary N hN

theorem finite_iff_curve (hN : 4 ≤ N) (P : ℕ → Prop) :
    {y : SectionFive.curve N hN | IsClosed ({y} : Set _) ∧
        P ((SectionFive.curve N hN ↘ Spec (.of ℚ)).residueDegree y)}.Finite ↔
      {x : Y1 N | IsClosed ({x} : Set (Y1 N)) ∧ P ((Y1.toSpec N).residueDegree x)}.Finite := by
  have := LocallyOfFiniteType.jacobsonSpace (SectionFive.curve N hN ↘ Spec (.of ℚ))
  rw [SporadicCompactification.finite_closedPoints_degree_iff _ (Y1ToCurve N hN)
    (Y1ToCurve_finite_boundary N hN) P, Y1ToCurve_comp]

theorem isSporadic_iff_curve (hN : 4 ≤ N) (x : Y1 N) :
    SporadicLifts.IsSporadic (SectionFive.curve N hN ↘ Spec (.of ℚ)) (Y1ToCurve N hN x) ↔
      IsSporadic (Y1.toSpec N) x := by
  have := LocallyOfFiniteType.jacobsonSpace (SectionFive.curve N hN ↘ Spec (.of ℚ))
  have h := SporadicCompactification.isSporadic_openImmersion_iff
    (SectionFive.curve N hN ↘ Spec (.of ℚ)) (Y1ToCurve N hN) (Y1ToCurve_finite_boundary N hN) x
  rw [Y1ToCurve_comp] at h
  exact h.symm

end YOne

/-! ### The `j`-invariant on `Y₁(N)` -/

section J

open NajmanSupersingular.YOneModel RationalYOneCompactification SporadicIsogenyDescent
open TauCeti.AlgebraicGeometry

variable (N : ℕ) [NeZero N]

/-- `Y1.j` is the library's rational `j` transported along `Y1Iso` (the proof is that of the
private `SectionFiveForgetfulOpen.productIso_rationalYOneJ`). -/
theorem Y1_j_eq : (Y1Iso N).hom.appTop (rationalYOneJ N) = Y1.j N := by
  let B := Spec (.of ℚ)
  let i := EllObj.yOneι B N
  have hb : (productIso N B).hom ≫ (prod.snd ≫ UniversalTate.yOneι N) = i.base ≫ prod.snd := by
    rw [← Category.assoc]
    change (prod.lift _ _ ≫ prod.snd) ≫ UniversalTate.yOneι N = _
    rw [prod.lift_snd, forgetBase_comp]
  rw [rationalYOneJ, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hb]
  exact EllipticCurveGeom.appTop_j_of_isPullback (i.isPullback.paste_horiz
    (EllObj.isPullback_prodCurveProj B UniversalTate.curveGeom))
    (by rw [EllObj.Hom.zero_total_assoc, EllObj.zero_prodCurveProj, Category.assoc])

theorem Y1_jValue_comp_inv {K : Type} [Field K] (f : Spec (.of K) ⟶ rationalYOne N) :
    Y1.jValue (f ≫ (Y1Iso N).inv) = rationalYOneJValue f := by
  have hz : (Y1Iso N).inv.appTop (Y1.j N) = rationalYOneJ N := by
    rw [← Y1_j_eq, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
  unfold Y1.jValue rationalYOneJValue
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hz]

theorem Y1_jValue_comp_specMap {K L : Type} [Field K] [Field L] (φ : K →+* L)
    (f : Spec (.of K) ⟶ Y1 N) :
    Y1.jValue (Spec.map (CommRingCat.ofHom φ) ≫ f) = φ (Y1.jValue f) := by
  simp only [Y1.jValue, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact congrArg (fun h : Γ(Spec (.of K), ⊤) ⟶ CommRingCat.of L ↦ h (f.appTop (Y1.j N)))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))

/-- The rational `j` of a field point is the `j`-invariant of its Tate normal form (the proof is
that of the private `NajmanSupersingular.YOneModel.yOneJValue_eq`). -/
theorem rationalYOneJValue_eq_geometricYOneJ {F : Type} [Field F] [DecidableEq F]
    (f : Spec (.of F) ⟶ rationalYOne N) :
    rationalYOneJValue f = geometricYOneJ (f ≫ prod.snd) := by
  have h : rationalYOneJValue f = (Scheme.ΓSpecIso (.of F)).hom
      (((f ≫ prod.snd) ≫ UniversalTate.yOneι N).appTop UniversalTate.curveGeom.j) := by
    rw [rationalYOneJValue, rationalYOneJ, Category.assoc, Scheme.Hom.comp_appTop _ (prod.snd ≫ _),
      CommRingCat.comp_apply]
  rw [h]
  let t := (f ≫ prod.snd) ≫ UniversalTate.yOneι N
  let φ := Spec.preimage t
  let W := WeierstrassCurve.UniversalTate.curveULift
  have ht : Spec.map φ = t := Spec.map_preimage t
  have hφ := congrArg (fun g : Γ(Spec (.of (ULift WeierstrassCurve.UniversalTate.Ring)), ⊤) ⟶
      CommRingCat.of F ↦ g ((Scheme.ΓSpecIso _).inv W.j)) (Scheme.ΓSpecIso_naturality φ)
  change (Scheme.ΓSpecIso (.of F)).hom (t.appTop W.toEllipticCurveGeom.j) = _
  rw [W.j_toEllipticCurveGeom, ← ht]
  change (Scheme.ΓSpecIso (.of F)).hom ((Spec.map φ).appTop ((Scheme.ΓSpecIso _).inv W.j)) =
    φ ((Scheme.ΓSpecIso _).hom ((Scheme.ΓSpecIso _).inv W.j)) at hφ
  let e := Scheme.ΓSpecIso (.of (ULift WeierstrassCurve.UniversalTate.Ring))
  have hj : e.hom (e.inv W.j) = W.j := by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  rw [hφ]
  change φ (e.hom (e.inv W.j)) = _
  rw [hj, ← WeierstrassCurve.map_j]
  simp only [geometricYOneJ, tateNormalFormJ, WeierstrassCurve.j_eq, W,
    WeierstrassCurve.UniversalTate.map_curveULift, UniversalTate.coe_yOnePointsEquiv_apply]
  rfl

end J

/-! ### The forgetful maps -/

section Forget

open TauCeti.AlgebraicGeometry EllipticCurveGeom MonoidalCategory MonObj

universe u

/-- The proof of the private `SectionFiveForgetfulOpen.exactOrder_pow`. -/
theorem exactOrder_pow {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {M d : ℕ}
    (hd : 0 < d) (hP : E.IsOfNaiveExactOrder P (M * d)) :
    E.IsOfNaiveExactOrder (P ^ d) M := by
  refine ⟨?_, fun k hk hkM ↦ ?_⟩
  · rw [← pow_mul, Nat.mul_comm d M, hP.pow_eq_one]
  · rw [isEmpty_equalizer_congr ((pow_mul P d k).symm.trans
      (congrArg (fun n : ℕ ↦ P ^ n) (Nat.mul_comm d k))) rfl]
    exact hP.isEmpty_equalizer (Nat.mul_dvd_mul_right hk d)
      (fun heq ↦ hkM (Nat.eq_of_mul_eq_mul_right hd heq))

/-- The proof of the private `SectionFiveForgetfulOpen.existsUnique_forgetfulFamily`. -/
theorem existsUnique_forget {B : Scheme.{u}} {M d : ℕ} [NeZero M] [NeZero (M * d)] (hM : 4 ≤ M)
    (hd : 0 < d) :
    ∃! k : EllObj.yOne B (M * d) ⟶ EllObj.yOne B M,
      pointsPullback k.isPullback k.zero_total EllObj.yOnePoint = EllObj.yOnePoint ^ d := by
  have h := EllObj.existsUnique_hom_yOne (B := B) hM
    (exactOrder_pow hd (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := M * d)))
  refine (existsUnique_congr ?_).mp h
  intro k
  rw [pointsPullback_comp (EllObj.yOneι B M).isPullback (EllObj.yOneι B M).zero_total
    k.isPullback k.zero_total]
  rfl

end Forget

/-! ### Function fields of compactifications -/

section FunctionField

/-- Two integral schemes over `ℚ` containing the same integral scheme as an open subscheme have
`ℚ`-isomorphic function fields, hence the same gonality. -/
theorem gonality_functionField_eq {U X Y : Scheme.{0}} [U.Over (Spec (.of ℚ))]
    [X.Over (Spec (.of ℚ))] [Y.Over (Spec (.of ℚ))] [IsIntegral U] [IsIntegral X] [IsIntegral Y]
    (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j] [i.IsOver (Spec (.of ℚ))]
    [j.IsOver (Spec (.of ℚ))] :
    TauCeti.gonality ℚ X.functionField = TauCeti.gonality ℚ Y.functionField := by
  have : IsDominant i := i.isDominant_of_isOpenMap i.isOpenEmbedding.isOpenMap
  have : IsDominant j := j.isDominant_of_isOpenMap j.isOpenEmbedding.isOpenMap
  let a : X.functionField ≃ₐ[ℚ] U.functionField :=
    AlgEquiv.ofRingEquiv (f := i.functionFieldEquiv) (i.functionFieldMap_algebraMap ℚ)
  let b : Y.functionField ≃ₐ[ℚ] U.functionField :=
    AlgEquiv.ofRingEquiv (f := j.functionFieldEquiv) (j.functionFieldMap_algebraMap ℚ)
  exact (a.trans b.symm).gonality_eq

end FunctionField

end GonalityDelta
