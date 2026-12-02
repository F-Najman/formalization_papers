import Theorem12FullLevelFrobenius
import IgusaTameActionPairing

/-!
# Frobenius on the full-level modular scheme

The representing family of full level is compatible with change of the ground field.
This identifies the Frobenius endomorphism with the base change of absolute
Frobenius on the same full-level moduli scheme over the prime field.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry IgusaPrincipalMass IgusaFullLevelUniversal
open WeierstrassCurve WeierstrassCurve.Affine NajmanSupersingular
open scoped MatrixGroups

namespace Theorem12FullLevel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

section Rebase

variable {B C : Scheme.{u}} (g : B ⟶ C)

private abbrev rebase (E : EllObj B) : EllObj C :=
  ⟨E.base, E.structureMap ≫ g, E.curve⟩

private def rebaseHom {E E' : EllObj B} (f : E ⟶ E') : rebase g E ⟶ rebase g E' :=
  ⟨f.base, by simp only [rebase, ← Category.assoc, f.base_structureMap],
    f.total, f.isPullback, f.zero_total⟩

private def rebaseMark (N : ℕ) [NeZero N] (E : EllObj B) :
    (ModuliProblem.gamma B N).obj (op E) ≃
      (ModuliProblem.gamma C N).obj (op (rebase g E)) :=
  (ModuliProblem.gammaEquiv E).trans (ModuliProblem.gammaEquiv (rebase g E)).symm

private theorem rebaseMark_map (N : ℕ) [NeZero N] {E E' : EllObj B} (f : E ⟶ E')
    (β : (ModuliProblem.gamma B N).obj (op E')) :
    rebaseMark g N E ((ModuliProblem.gamma B N).map f.op β) =
      (ModuliProblem.gamma C N).map (rebaseHom g f).op (rebaseMark g N E' β) := by
  unfold rebaseMark
  rfl

end Rebase

section WeierstrassChange

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

private theorem projModelPoints_zero :
    (W.projModelPointsEquiv.symm (0 : W.toAffine.Point)).val = W.projModelZero :=
  congrArg Subtype.val
    (W.projModelPointsEquiv.symm_apply_eq.mpr W.projModelPointsEquiv_projModelZero.symm)

private theorem projModelPoints_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    (W.projModelPointsEquiv.symm (.some x y h)).val = W.projModelAffinePoint h.1 := by
  let p : {g : Spec (.of K) ⟶ W.projModel // g ≫ W.projModelOver = 𝟙 _} :=
    ⟨W.projModelAffinePoint h.1, W.projModelAffinePoint_projModelOver h.1⟩
  have hp : W.projModelPointsEquiv p = .some x y h := by
    let hP : (W.toProjective.map (RingHom.id K)).Equation ![x, y, 1] :=
      (Projective.equation_some (W' := W.toProjective.map (RingHom.id K)) x y).mpr h.1
    have hu : IsUnit (![x, y, 1] (2 : Fin 3)) := by simp
    exact (W.projModelPointsEquiv_projModelPoint hP hu).trans
      (Projective.Point.toAffine_some ((Projective.nonsingular_some x y).mpr h))

  exact congrArg Subtype.val (W.projModelPointsEquiv.symm_apply_eq.mpr hp.symm)

variable (f : K →+* K)

private theorem projected_point_mapAlong [DecidableEq K] (P : W.toAffine.Point) :
    ((W.map f).projModelPointsEquiv.symm (P.mapAlong f f.injective)).val ≫
        W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom f) ≫ (W.projModelPointsEquiv.symm P).val := by
  rcases P with _ | ⟨x, y, h⟩
  · change ((W.map f).projModelPointsEquiv.symm (0 : (W.map f).toAffine.Point)).val ≫
        W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom f) ≫ (W.projModelPointsEquiv.symm 0).val
    rw [projModelPoints_zero, projModelPoints_zero]
    exact projModelZero_projModelBaseChange W f
  · rw [Point.mapAlong_some, projModelPoints_some, projModelPoints_some]
    exact projModelAffinePoint_projModelBaseChange W f h.1

variable {B : Scheme.{u}} (g : Spec (.of K) ⟶ B)
private def weierstrassChange (hf : Spec.map (CommRingCat.ofHom f) ≫ g = g) :
    rebase g (weierstrassEllObj (W.map f)) ⟶ rebase g (weierstrassEllObj W) where
  base := Spec.map (CommRingCat.ofHom f)
  base_structureMap := by
    change Spec.map (CommRingCat.ofHom f) ≫ (𝟙 (Spec (.of K))) ≫ g = 𝟙 _ ≫ g
    simp only [Category.id_comp, hf]
  total := (W.map f).toEllipticCurveGeomIso.hom ≫ W.projModelBaseChange f ≫
    W.toEllipticCurveGeomIso.inv
  isPullback := isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange W f
  zero_total := zero_toEllipticCurveGeomIso_hom_projModelBaseChange W f

private theorem point_pullback_weierstrassChange [DecidableEq K]
    (hf : Spec.map (CommRingCat.ofHom f) ≫ g = g) (P :
    𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap) :
    ((W.map f).toEllipticCurveGeomPointsMulEquiv
        (EllipticCurveGeom.pointsPullback (weierstrassChange W f g hf).isPullback
          (weierstrassChange W f g hf).zero_total P)).toAdd =
      (W.toEllipticCurveGeomPointsMulEquiv P).toAdd.mapAlong f f.injective := by
  let a := weierstrassChange W f g hf
  let Q : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (W.map f).toEllipticCurveGeom.structureMap :=
    EllipticCurveGeom.pointsPullback a.isPullback a.zero_total P
  let P₀ := (W.toEllipticCurveGeomPointsMulEquiv P).toAdd
  let Q₀ := ((W.map f).toEllipticCurveGeomPointsMulEquiv Q).toAdd
  have hp := W.toEllipticCurveGeomPointsMulEquiv_symm_apply_left (.ofAdd P₀)
  have hq := (W.map f).toEllipticCurveGeomPointsMulEquiv_symm_apply_left (.ofAdd Q₀)
  simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, P₀] at hp
  simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, Q₀] at hq
  have hc := EllipticCurveGeom.pointsPullback_left_comp a.isPullback a.zero_total P
  change Q.left ≫ ((W.map f).toEllipticCurveGeomIso.hom ≫ W.projModelBaseChange f ≫
    W.toEllipticCurveGeomIso.inv) = Spec.map (CommRingCat.ofHom f) ≫ P.left at hc
  have h₁ : ((W.map f).projModelPointsEquiv.symm Q₀).val ≫ W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom f) ≫ (W.projModelPointsEquiv.symm P₀).val := by
    apply (cancel_mono W.toEllipticCurveGeomIso.inv).mp
    rw [Category.assoc, Category.assoc, ← hp, ← hc, hq, Category.assoc, Iso.inv_hom_id_assoc]
  change Q₀ = P₀.mapAlong f f.injective
  apply (W.map f).projModelPointsEquiv.symm.injective
  apply Subtype.ext
  apply (W.isPullback_projModelBaseChange f).hom_ext
  · exact h₁.trans (projected_point_mapAlong W f P₀).symm
  · exact ((W.map f).projModelPointsEquiv.symm Q₀).property.trans
      ((W.map f).projModelPointsEquiv.symm (P₀.mapAlong f f.injective)).property.symm

end WeierstrassChange

section BaseChange

variable {k K : Type u} [Field k] [Field K]
variable (g : Spec (.of K) ⟶ Spec (.of k)) {N : ℕ} [NeZero N]
variable (hk : (N : k) ≠ 0) (hK : (N : K) ≠ 0) (hlevel : 3 ≤ N)

private abbrev U := universalFamily K N hK hlevel
private abbrev U₀ := universalFamily k N hk hlevel
private abbrev α := universalMark K N hK hlevel
private abbrev α₀ := universalMark k N hk hlevel
private abbrev π : fullLevelScheme K N ⟶ Spec (.of K) := (U hK hlevel).structureMap
private abbrev π₀ : fullLevelScheme k N ⟶ Spec (.of k) := (U₀ hk hlevel).structureMap

private def projectionFamily : rebase g (U hK hlevel) ⟶ U₀ hk hlevel :=
  (existsUnique_universalFamily k N hk hlevel (rebaseMark g N _ (α hK hlevel))).exists.choose

private theorem projectionFamily_mark :
    (ModuliProblem.gamma (Spec (.of k)) N).map (projectionFamily g hk hK hlevel).op
      (α₀ hk hlevel) = rebaseMark g N _ (α hK hlevel) :=
  (existsUnique_universalFamily k N hk hlevel (rebaseMark g N _ (α hK hlevel))).exists.choose_spec.2

/-- Forgetting the extension of the scalars on the full-level moduli scheme. -/
def fullLevelBaseChangeProjection : fullLevelScheme K N ⟶ fullLevelScheme k N :=
  (projectionFamily g hk hK hlevel).base

@[reassoc]
theorem fullLevelBaseChangeProjection_over :
    fullLevelBaseChangeProjection g hk hK hlevel ≫ π₀ hk hlevel = π hK hlevel ≫ g := by
  exact (projectionFamily g hk hK hlevel).base_structureMap

/-- A classifying map over the extension field followed by the projection classifies
the same marking after forgetting the extension field. -/
theorem classify_rebase {E : EllObj (Spec (.of K))}
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj (op E)) :
    classifyFullLevel (rebaseMark g N E β) =
      classifyFullLevel β ≫ fullLevelBaseChangeProjection g hk hK hlevel := by
  obtain ⟨f, hf, _⟩ := existsUnique_universalFamily K N hK hlevel β
  calc
    classifyFullLevel (rebaseMark g N E β) =
        f.base ≫ (projectionFamily g hk hK hlevel).base := by
      conv_lhs => rw [← hf.2, rebaseMark_map, ← projectionFamily_mark g hk hK hlevel,
        classifyFullLevel_map, classifyFullLevel_map, classify_universalMark]
      change _ ≫ (_ ≫ 𝟙 (fullLevelScheme k N)) = _
      rw [Category.comp_id]
      rfl
    _ = _ := congrArg (· ≫ fullLevelBaseChangeProjection g hk hK hlevel) hf.1

/-- Change of the full marking commutes with the projection to the ground-field model. -/
@[reassoc] theorem schemeIso_baseChangeProjection (m : GL (Fin 2) (ZMod N)) :
    (IgusaTameAction.schemeIso hK hlevel m).hom ≫ fullLevelBaseChangeProjection g hk hK hlevel =
      fullLevelBaseChangeProjection g hk hK hlevel ≫ (IgusaTameAction.schemeIso hk hlevel m).hom := by
  let β := α hK hlevel
  have he : rebaseMark g N _ (IgusaTameAction.changeMark m β) =
      IgusaTameAction.changeMark m (rebaseMark g N _ β) := by
    apply (ModuliProblem.gammaEquiv _).injective
    apply Subtype.ext
    simp only [rebaseMark, Equiv.trans_apply, Equiv.apply_symm_apply, IgusaTameAction.changeMark,
      ModuliProblem.gammaEquiv_gammaAction_hom_app]
  have H := congrArg classifyFullLevel he
  rwa [classify_rebase g hk hK hlevel, IgusaTameAction.classify_changeMark hK hlevel,
    IgusaTameAction.classify_changeMark hk hlevel, classify_rebase g hk hK hlevel,
    show classifyFullLevel β = 𝟙 _ from classify_universalMark K N hK hlevel,
    Category.id_comp, Category.id_comp] at H

local notation "A" => pullback (π₀ hk hlevel) g

private abbrev pullbackFamilyGround : EllObj (Spec (.of k)) :=
  (U₀ hk hlevel).baseChangeFunctor.obj (Over.mk (pullback.fst (π₀ hk hlevel) g))

private abbrev pullbackFamilyProjection : pullbackFamilyGround g hk hlevel ⟶ U₀ hk hlevel :=
  (U₀ hk hlevel).baseChangeFunctorHom (Over.mk (pullback.fst (π₀ hk hlevel) g))

private def pullbackFamily : EllObj (Spec (.of K)) :=
  ⟨A, pullback.snd _ _, (pullbackFamilyGround g hk hlevel).curve⟩

private def pullbackFamilyComparison :
    rebase g (pullbackFamily g hk hlevel) ⟶ U₀ hk hlevel :=
  let f := pullbackFamilyProjection g hk hlevel
  ⟨f.base, by exact pullback.condition, f.total, f.isPullback, f.zero_total⟩

private def pullbackMark :
    (ModuliProblem.gamma (Spec (.of K)) N).obj (op (pullbackFamily g hk hlevel)) :=
  (rebaseMark g N _).symm
    ((ModuliProblem.gamma (Spec (.of k)) N).map (pullbackFamilyComparison g hk hlevel).op
      (α₀ hk hlevel))

private theorem rebase_pullbackMark :
    rebaseMark g N _ (pullbackMark g hk hlevel) =
      (ModuliProblem.gamma (Spec (.of k)) N).map (pullbackFamilyComparison g hk hlevel).op
        (α₀ hk hlevel) :=
  Equiv.apply_symm_apply _ _

private def pullbackFamilyToUniversal : pullbackFamily g hk hlevel ⟶ U hK hlevel :=
  (existsUnique_universalFamily K N hK hlevel (pullbackMark g hk hlevel)).exists.choose

private theorem pullbackFamilyToUniversal_mark :
    (ModuliProblem.gamma (Spec (.of K)) N).map (pullbackFamilyToUniversal g hk hK hlevel).op
      (α hK hlevel) = pullbackMark g hk hlevel :=
  (existsUnique_universalFamily K N hK hlevel (pullbackMark g hk hlevel)).exists.choose_spec.2

private theorem pullbackFamilyToUniversal_base_projection :
    (pullbackFamilyToUniversal g hk hK hlevel).base ≫
      fullLevelBaseChangeProjection g hk hK hlevel = pullback.fst (π₀ hk hlevel) g := by
  unfold pullbackFamilyToUniversal
  rw [(existsUnique_universalFamily K N hK hlevel (pullbackMark g hk hlevel)).exists.choose_spec.1,
    ← classify_rebase, rebase_pullbackMark, classifyFullLevel_map, classify_universalMark]
  change pullback.fst (π₀ hk hlevel) g ≫ 𝟙 (fullLevelScheme k N) = _
  exact Category.comp_id _

private def mapToPullback : fullLevelScheme K N ⟶ A :=
  pullback.lift (fullLevelBaseChangeProjection g hk hK hlevel) (π hK hlevel)
    (fullLevelBaseChangeProjection_over g hk hK hlevel)

private def universalToPullbackGround :
    rebase g (U hK hlevel) ⟶ rebase g (pullbackFamily g hk hlevel) :=
  EllObj.Hom.lift (pullbackFamilyComparison g hk hlevel) (projectionFamily g hk hK hlevel)
    (mapToPullback g hk hK hlevel) (by exact pullback.lift_fst _ _ _)

private def universalToPullback : U hK hlevel ⟶ pullbackFamily g hk hlevel :=
  let f := universalToPullbackGround g hk hK hlevel
  ⟨f.base, by change mapToPullback g hk hK hlevel ≫ pullback.snd _ _ = _
              exact pullback.lift_snd _ _ _,
    f.total, f.isPullback, f.zero_total⟩

private theorem universalToPullback_mark :
    (ModuliProblem.gamma (Spec (.of K)) N).map (universalToPullback g hk hK hlevel).op
      (pullbackMark g hk hlevel) = α hK hlevel := by
  apply (rebaseMark g N _).injective
  rw [rebaseMark_map, rebase_pullbackMark, ← Functor.map_comp_apply, ← op_comp]
  have h : rebaseHom g (universalToPullback g hk hK hlevel) ≫
      pullbackFamilyComparison g hk hlevel = projectionFamily g hk hK hlevel :=
    EllObj.Hom.lift_comp (pullbackFamilyComparison g hk hlevel)
      (projectionFamily g hk hK hlevel) (mapToPullback g hk hK hlevel)
      (pullback.lift_fst _ _ _)
  rw [h, projectionFamily_mark]

/-- The actual fine full-level curve over an extension field is the pullback of the
actual fine curve over the ground field. -/
theorem fullLevel_isPullback_baseChangeProjection :
    IsPullback (fullLevelBaseChangeProjection g hk hK hlevel) (π hK hlevel) (π₀ hk hlevel) g := by
  let f := mapToPullback g hk hK hlevel
  let r := (pullbackFamilyToUniversal g hk hK hlevel).base
  have hr : r ≫ f = 𝟙 _ := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, f, mapToPullback, pullback.lift_fst, Category.id_comp]
        using pullbackFamilyToUniversal_base_projection g hk hK hlevel
    · simp only [Category.assoc, f, mapToPullback, pullback.lift_snd, Category.id_comp]
      exact (pullbackFamilyToUniversal g hk hK hlevel).base_structureMap
  have hf : f ≫ r = 𝟙 _ := by
    let j := universalToPullback g hk hK hlevel ≫ pullbackFamilyToUniversal g hk hK hlevel
    have hj : (ModuliProblem.gamma (Spec (.of K)) N).map j.op (α hK hlevel) = α hK hlevel := by
      change ((ModuliProblem.gamma (Spec (.of K)) N).map
        ((universalToPullback g hk hK hlevel ≫ pullbackFamilyToUniversal g hk hK hlevel).op))
          (α hK hlevel) = _
      rw [op_comp, Functor.map_comp_apply, pullbackFamilyToUniversal_mark, universalToPullback_mark]
    have hb := congrArg classifyFullLevel hj
    rw [classifyFullLevel_map, classify_universalMark] at hb
    change (f ≫ r) ≫ 𝟙 (fullLevelScheme K N) = 𝟙 _ at hb
    exact (Category.comp_id (f ≫ (r : A ⟶ fullLevelScheme K N))).symm.trans hb
  let e : fullLevelScheme K N ≅ A := ⟨f, r, hf, hr⟩
  exact (IsPullback.of_hasPullback (π₀ hk hlevel) g).of_iso e.symm (.refl _) (.refl _)
    (.refl _) (by simpa [e, r] using (pullbackFamilyToUniversal_base_projection g hk hK hlevel).symm)
      (by change pullback.snd (π₀ hk hlevel) g ≫ 𝟙 _ = r ≫ π hK hlevel
          rw [Category.comp_id]
          exact (pullbackFamilyToUniversal g hk hK hlevel).base_structureMap.symm)
      (by simp) (by simp)

/-- Frobenius on the K-base change of the full-level curve over the field of characteristic p.
The definition uses the absolute Frobenius of the ground-field model on the first factor
and fixes the K-structure map. -/
def fullLevelFrobeniusPower (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : Nat.card k = p ^ 1) (r : ℕ) : fullLevelScheme K N ⟶ fullLevelScheme K N := by
  let h0 := Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p)
  let F := (fullLevelScheme k N).iterateFrobenius p
    (Scheme.natCast_eq_zero_of_hom (π₀ hk hlevel) h0) r
  have h1 : (Spec (.of k)).iterateFrobenius p h0 1 = 𝟙 _ :=
    Scheme.iterateFrobenius_spec_eq_id k 1 hp
  have hbase : (Spec (.of k)).iterateFrobenius p h0 r = 𝟙 _ := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Scheme.iterateFrobenius_succ, ← Scheme.iterateFrobenius_one, h1, Category.comp_id, ih]
  refine (fullLevel_isPullback_baseChangeProjection g hk hK hlevel).lift
    (fullLevelBaseChangeProjection g hk hK hlevel ≫ F) (π hK hlevel) ?_
  have hF : F ≫ π₀ hk hlevel = π₀ hk hlevel := by
    change (fullLevelScheme k N).iterateFrobenius p _ r ≫ π₀ hk hlevel = _
    rw [Scheme.iterateFrobenius_naturality _ h0 (π₀ hk hlevel) r, hbase, Category.comp_id]
  rw [Category.assoc, hF, fullLevelBaseChangeProjection_over]

@[reassoc]
theorem fullLevelFrobeniusPower_over (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : Nat.card k = p ^ 1) (r : ℕ) :
    fullLevelFrobeniusPower g hk hK hlevel p hp r ≫ π hK hlevel = π hK hlevel :=
  (fullLevel_isPullback_baseChangeProjection g hk hK hlevel).lift_snd _ _ _

@[reassoc]
theorem fullLevelFrobeniusPower_projection (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : Nat.card k = p ^ 1) (r : ℕ) :
    fullLevelFrobeniusPower g hk hK hlevel p hp r ≫ fullLevelBaseChangeProjection g hk hK hlevel =
      fullLevelBaseChangeProjection g hk hK hlevel ≫
        (fullLevelScheme k N).iterateFrobenius p
          (Scheme.natCast_eq_zero_of_hom (π₀ hk hlevel)
            (Scheme.natCast_spec_eq_zero (CommRingCat.of k))) r :=
  (fullLevel_isPullback_baseChangeProjection g hk hK hlevel).lift_fst _ _ _

section GeometricPoints

variable (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p]
variable (hp : Nat.card k = p ^ 1)

/-- Over the prime-field model, the geometric Frobenius image of a point is
classified by precomposition with its residue-field Frobenius. -/
theorem fullLevelFrobeniusPower_point_projection (r : ℕ)
    (x : Spec (.of K) ⟶ fullLevelScheme K N) :
    (x ≫ fullLevelFrobeniusPower g hk hK hlevel p hp r) ≫
        fullLevelBaseChangeProjection g hk hK hlevel =
      Spec.map (CommRingCat.ofHom (iterateFrobenius K p r)) ≫ x ≫
        fullLevelBaseChangeProjection g hk hK hlevel := by
  rw [Category.assoc, fullLevelFrobeniusPower_projection]
  have h := Scheme.iterateFrobenius_naturality (p := p)
    (Scheme.natCast_spec_eq_zero (CommRingCat.of K))
    (Scheme.natCast_eq_zero_of_hom (π₀ hk hlevel)
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k)))
    (x ≫ fullLevelBaseChangeProjection g hk hK hlevel) r
  simpa only [Category.assoc, Scheme.Spec_map_iterateFrobenius] using h.symm

private def pUnit : (ZMod N)ˣ :=
  ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h ↦ hK ((CharP.cast_eq_zero_iff K p N).mpr h)))

private def unitDiagonal (a : Fin 2 → (ZMod N)ˣ) : GL (Fin 2) (ZMod N) :=
  let std := Module.Basis.finTwoProd (ZMod N)
  std.toGL (std.equiv (std.unitsSMul a) (Equiv.refl _))

omit [NeZero N] in
private theorem unitDiagonal_matrix (a : Fin 2 → (ZMod N)ˣ) :
    (↑(unitDiagonal a) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      Matrix.diagonal (fun i ↦ (a i : ZMod N)) := by
  ext i j
  rw [unitDiagonal, Module.Basis.coe_toGL, LinearMap.toMatrix_apply]
  by_cases hij : i = j
  · subst j
    simp [Module.Basis.unitsSMul_apply, Units.smul_def]
  · simp [Module.Basis.unitsSMul_apply, Units.smul_def, hij]

/-- The diagonal basis change that restores the Weil pairing after second Frobenius. -/
def frobeniusPairingCorrection : GL (Fin 2) (ZMod N) :=
  unitDiagonal ![1, (pUnit hK p ^ 2)⁻¹]

/-- The scalar diamond on an individual Weil-pairing fibre. -/
def normalizedScalarDiamond : fullLevelScheme K N ≅ fullLevelScheme K N :=
  IgusaTameAction.schemeIso hK hlevel (unitDiagonal ![pUnit hK p, (pUnit hK p)⁻¹])

/-- The diagonal matrix for the normalized scalar diamond has determinant one. -/
def normalizedScalarMatrix : SL(2, ZMod N) :=
  ⟨↑(unitDiagonal ![pUnit hK p, (pUnit hK p)⁻¹]), by
    rw [unitDiagonal_matrix, Matrix.det_diagonal, Fin.prod_univ_two]
    change (↑(pUnit hK p * (pUnit hK p)⁻¹) : ZMod N) = 1
    rw [mul_inv_cancel, Units.val_one]⟩

theorem normalizedScalarDiamond_eq_schemeIso_sl :
    normalizedScalarDiamond hK hlevel p =
      IgusaTameAction.schemeIso hK hlevel
        (Matrix.SpecialLinearGroup.toGL (normalizedScalarMatrix hK p)) := by
  unfold normalizedScalarDiamond
  congr 1
  apply Units.ext
  rfl

/-- Second Frobenius followed by the diagonal correction on the full-level scheme. -/
def twistedFullLevelFrobeniusSquared : fullLevelScheme K N ⟶ fullLevelScheme K N :=
  fullLevelFrobeniusPower g hk hK hlevel p hp 2 ≫
    (IgusaTameAction.schemeIso hK hlevel (frobeniusPairingCorrection hK p)).hom

@[reassoc]
theorem twistedFullLevelFrobeniusSquared_over :
    twistedFullLevelFrobeniusSquared g hk hK hlevel p hp ≫ π hK hlevel = π hK hlevel := by
  have h : (IgusaTameAction.schemeIso hK hlevel (frobeniusPairingCorrection hK p)).hom ≫
      π hK hlevel = π hK hlevel :=
    (IgusaTameAction.familyMap hK hlevel (frobeniusPairingCorrection hK p)).base_structureMap
  rw [twistedFullLevelFrobeniusSquared, Category.assoc, h, fullLevelFrobeniusPower_over]

private theorem scalarFrobeniusSquared_over (hp : Nat.card k = p ^ 1) :
    Spec.map (CommRingCat.ofHom (iterateFrobenius K p 2)) ≫ g = g := by
  rw [Scheme.Spec_map_iterateFrobenius,
    Scheme.iterateFrobenius_naturality
      (Scheme.natCast_spec_eq_zero (CommRingCat.of K))
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k)) g]
  have h := Scheme.iterateFrobenius_spec_eq_id k 1 hp
  rw [Scheme.iterateFrobenius_one] at h
  rw [show (2 : ℕ) = 1 + 1 from rfl, Scheme.iterateFrobenius_succ,
    Scheme.iterateFrobenius_one, h, Category.comp_id, Category.comp_id]

variable [DecidableEq K] [IsAlgClosed K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

private abbrev frobRing := iterateFrobenius K p 2
private abbrev FrobModel := W.map (frobRing (K := K) p)
private abbrev Level (V : WeierstrassCurve K) [V.IsElliptic] :=
  (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj V))

private def frobeniusMark (α : Level (N := N) W) : Level (N := N) (FrobModel p W) :=
  (rebaseMark g N _).symm
    ((ModuliProblem.gamma (Spec (.of k)) N).map
      (weierstrassChange W (frobRing p) g (scalarFrobeniusSquared_over g p hp)).op
      (rebaseMark g N _ α))

private theorem frobeniusMark_basis (α : Level (N := N) W) :
    fullLevelEquivBasis (FrobModel p W) N hK (frobeniusMark g p hp W α) =
      frobeniusBasis p W N (fullLevelEquivBasis W N hK α) := by
  ext i : 1
  apply Subtype.ext
  rw [fullLevelEquivBasis_apply]
  let f := weierstrassChange W (frobRing p) g (scalarFrobeniusSquared_over g p hp)
  let β := rebaseMark g N _ α
  have hl :
      (ModuliProblem.gammaEquiv (weierstrassEllObj (FrobModel p W))
        (frobeniusMark g p hp W α)) =
        (ModuliProblem.gammaEquiv (rebase g (weierstrassEllObj (FrobModel p W)))
          ((ModuliProblem.gamma (Spec (.of k)) N).map f.op β)) := by
    exact Equiv.apply_symm_apply (ModuliProblem.gammaEquiv (weierstrassEllObj (FrobModel p W))) _
  have hm : ModuliProblem.gammaEquiv (rebase g (weierstrassEllObj W)) β =
      ModuliProblem.gammaEquiv (weierstrassEllObj W) α :=
    Equiv.apply_symm_apply _ _
  rw [hl, ModuliProblem.gammaEquiv_map, hm]
  let P := (ModuliProblem.gammaEquiv (weierstrassEllObj W) α).val
    (.ofAdd (Module.Basis.finTwoProd (ZMod N) i))
  change ((FrobModel p W).toEllipticCurveGeomPointsMulEquiv
    (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total P)).toAdd = _
  rw [point_pullback_weierstrassChange W (frobRing p) g (scalarFrobeniusSquared_over g p hp)]
  change Point.mapAlong (frobRing (K := K) p) (frobRing (K := K) p).injective
    (W.toEllipticCurveGeomPointsMulEquiv P).toAdd = _
  dsimp only [P]
  rw [← fullLevelEquivBasis_apply]
  exact (W.coe_torsionMapAlong_apply (frobRing p) (N : ℤ)
    (fullLevelEquivBasis W N hK α i)).symm

omit [DecidableEq K] [IsAlgClosed K] in
private theorem classify_frobeniusMark (α : Level (N := N) W) :
    classifyFullLevel (frobeniusMark g p hp W α) = classifyFullLevel α ≫
      fullLevelFrobeniusPower g hk hK hlevel p hp 2 := by
  apply (fullLevel_isPullback_baseChangeProjection g hk hK hlevel).hom_ext
  · rw [fullLevelFrobeniusPower_point_projection,
      ← classify_rebase g hk hK hlevel, ← classify_rebase g hk hK hlevel]
    unfold frobeniusMark
    rw [Equiv.apply_symm_apply, classifyFullLevel_map]
    rfl
  · have hs : π hK hlevel = (fullLevelSchemeOver K N hK hlevel).hom :=
      universalFamily_structureMap K N hK hlevel
    have hα : classifyFullLevel α ≫ π hK hlevel = 𝟙 (Spec (.of K)) := by
      exact (congrArg (classifyFullLevel α ≫ ·) hs).trans
        (classifyFullLevel_comp_structure hK hlevel α)
    have hβ : classifyFullLevel (frobeniusMark g p hp W α) ≫ π hK hlevel = 𝟙 (Spec (.of K)) := by
      exact (congrArg (classifyFullLevel (frobeniusMark g p hp W α) ≫ ·) hs).trans
        (classifyFullLevel_comp_structure hK hlevel _)
    rw [Category.assoc, fullLevelFrobeniusPower_over, hα, hβ]

omit [NeZero N] in
private theorem basisMatrixEquiv_unitDiagonal {M : Type*} [AddCommGroup M] [Module (ZMod N) M]
    (b : Module.Basis (Fin 2) (ZMod N) M) (a : Fin 2 → (ZMod N)ˣ) :
    basisMatrixEquiv b (unitDiagonal a) = b.unitsSMul a := by
  let std := Module.Basis.finTwoProd (ZMod N)
  have he : unitDiagonal a = b.toGL (b.equiv (b.unitsSMul a) (Equiv.refl _)) := by
    apply Units.ext
    ext i j
    rw [unitDiagonal, Module.Basis.coe_toGL, Module.Basis.coe_toGL,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp [Module.Basis.unitsSMul_apply, Units.smul_def]
  rw [he]
  change b.map (b.toGL.symm (b.toGL _)) = _
  rw [MulEquiv.symm_apply_apply]
  ext i
  simp

/-- On each oriented geometric full-level point, the scheme endomorphism defined
from prime-field Frobenius has the expected normalized action on the marked basis. -/
theorem twistedFullLevelFrobeniusSquared_at_orientedLevel
    {ζ : Additive (rootsOfUnity N K)} (α : OrientedLevel W N hK ζ) :
    classifyFullLevel α.val ≫ twistedFullLevelFrobeniusSquared g hk hK hlevel p hp =
      classifyFullLevel (normalizedFrobeniusLevel p W N hK α).val := by
  let β := frobeniusMark g p hp W α.val
  let c := frobeniusPairingCorrection hK p
  have hβ : classifyFullLevel β =
      classifyFullLevel α.val ≫ fullLevelFrobeniusPower g hk hK hlevel p hp 2 :=
    classify_frobeniusMark g hk hK hlevel p hp W α.val
  have hb : IgusaTameAction.changeMark c β = (normalizedFrobeniusLevel p W N hK α).val := by
    apply (fullLevelEquivBasis (FrobModel p W) N hK).injective
    rw [IgusaTameAction.basis_changeMark]
    change basisMatrixEquiv (fullLevelEquivBasis _ N hK β) (unitDiagonal _) = _
    rw [basisMatrixEquiv_unitDiagonal]
    change (fullLevelEquivBasis _ N hK (frobeniusMark g p hp W α.val)).unitsSMul _ = _
    rw [frobeniusMark_basis]
    simp only [normalizedFrobeniusLevel, Equiv.apply_symm_apply]
    rfl
  change classifyFullLevel α.val ≫
    (fullLevelFrobeniusPower g hk hK hlevel p hp 2 ≫ (IgusaTameAction.schemeIso hK hlevel c).hom) = _
  rw [← Category.assoc, ← hβ, ← IgusaTameAction.classify_changeMark hK hlevel c β, hb]

/-- The diagonal scheme automorphism acts by the normalized scalar diamond on
points with the prescribed Weil pairing. -/
theorem normalizedScalarDiamond_at_orientedLevel
    {ζ : Additive (rootsOfUnity N K)} (α : OrientedLevel W N hK ζ) :
    classifyFullLevel α.val ≫ (normalizedScalarDiamond hK hlevel p).hom =
      classifyFullLevel (normalizedScalarLevel p W N hK α).val := by
  rw [normalizedScalarDiamond, ← IgusaTameAction.classify_changeMark]
  congr 1
  apply (fullLevelEquivBasis W N hK).injective
  rw [IgusaTameAction.basis_changeMark, basisMatrixEquiv_unitDiagonal]
  simp only [normalizedScalarLevel, Equiv.apply_symm_apply]
  rfl

/-- Twisted Frobenius squared and the scalar diamond agree on every geometric
supersingular point in the prescribed Weil-pairing fibre of the full-level scheme. -/
theorem fullLevelSchemeFrobeniusSquared_eq_diamond_at_supersingular
    (hss : W.IsSupersingular p) {ζ : Additive (rootsOfUnity N K)}
    (α : OrientedLevel W N hK ζ) :
    classifyFullLevel α.val ≫ twistedFullLevelFrobeniusSquared g hk hK hlevel p hp =
      classifyFullLevel α.val ≫ (normalizedScalarDiamond hK hlevel p).hom := by
  rw [twistedFullLevelFrobeniusSquared_at_orientedLevel,
    normalizedScalarDiamond_at_orientedLevel]
  exact classify_normalizedFrobeniusLevel_eq_normalizedScalarLevel p W N hK hlevel hss α

/-- On the full modular curve the uncorrected second Frobenius agrees with the
central scalar pI at each supersingular section, across Weil pairing fibres. -/
theorem fullLevelFrobeniusSquared_eq_scalar_at_supersingular
    (hss : W.IsSupersingular p) (α : Level (N := N) W) :
    classifyFullLevel α ≫ fullLevelFrobeniusPower g hk hK hlevel p hp 2 =
      classifyFullLevel α ≫ (IgusaTameAction.schemeIso hK hlevel
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (ZMod.unitOfCoprime p
          ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
            (fun h ↦ hK ((CharP.cast_eq_zero_iff K p N).mpr h)))))).hom := by
  let u := pUnit hK p
  let s := Matrix.GeneralLinearGroup.scalar (Fin 2) u
  let c := frobeniusPairingCorrection hK p
  have hc : s * c = unitDiagonal ![u, u⁻¹] := by
    apply Units.ext
    change (↑(Matrix.GeneralLinearGroup.scalar (Fin 2) u * frobeniusPairingCorrection hK p) : Matrix (Fin 2) (Fin 2) (ZMod N)) = _
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      frobeniusPairingCorrection, unitDiagonal_matrix, unitDiagonal_matrix, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [u, pow_two]
  let a : OrientedLevel W N hK (fullLevelWeilPairing W N hK α) := ⟨α, rfl⟩
  have h := fullLevelSchemeFrobeniusSquared_eq_diamond_at_supersingular g hk hK hlevel p hp W hss a
  apply (cancel_mono (IgusaTameAction.schemeIso hK hlevel c).hom).mp
  change (classifyFullLevel α ≫ _) ≫ _ = (classifyFullLevel α ≫ (IgusaTameAction.schemeIso hK hlevel s).hom) ≫ _
  simp only [Category.assoc, ← IgusaTameAction.schemeIso_mul, hc]
  exact h

#print axioms fullLevelFrobeniusSquared_eq_scalar_at_supersingular

end GeometricPoints

#print axioms fullLevel_isPullback_baseChangeProjection
#print axioms fullLevelFrobeniusPower_over
#print axioms fullLevelFrobeniusPower_projection
#print axioms fullLevelFrobeniusPower_point_projection
#print axioms normalizedScalarDiamond_eq_schemeIso_sl
#print axioms twistedFullLevelFrobeniusSquared_over
#print axioms twistedFullLevelFrobeniusSquared_at_orientedLevel
#print axioms fullLevelSchemeFrobeniusSquared_eq_diamond_at_supersingular

end BaseChange

end
end Theorem12FullLevel
