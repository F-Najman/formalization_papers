import IgusaPrincipalMassLevel
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic

/-!
# Invariance of the orientation of full level under isomorphism

The scheme isomorphism of an admissible Weierstrass change acts on field
points by the same formulas as its degree-one isogeny. The isogeny
transformation law for the Weil pairing then preserves the orientation.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve NajmanSupersingular
open WeierstrassCurve.Affine
open scoped MatrixGroups

namespace IgusaPrincipalMass

noncomputable section

universe u

variable {K : Type u} [Field K] [DecidableEq K]
variable (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)

private abbrev changeIsogeny : Isogeny (C • W) W :=
  variableChangeIsogeny C⁻¹ (inv_smul_smul C W)

omit [DecidableEq K] [W.IsElliptic] in
private theorem changeIsogeny_genericX :
    (changeIsogeny W C).fieldPullback (genericX W) =
      algebraMap K (C • W).toAffine.FunctionField ((C.u : K) ^ 2) * genericX (C • W) +
        algebraMap K (C • W).toAffine.FunctionField C.r := by
  simp only [changeIsogeny, genericX_def, fieldPullback_algebraMap, variableChangeIsogeny_pullback,
    variableChangePullback_apply, CoordinateRing.mk, AdjoinRoot.mk_C,
    CoordinateRing.variableChangeEquiv_symm_of_X]
  simp [← IsScalarTower.algebraMap_apply]

omit [DecidableEq K] [W.IsElliptic] in
private theorem changeIsogeny_genericY :
    (changeIsogeny W C).fieldPullback (genericY W) =
      algebraMap K (C • W).toAffine.FunctionField ((C.u : K) ^ 3) * genericY (C • W) +
        algebraMap K (C • W).toAffine.FunctionField ((C.u : K) ^ 2 * C.s) * genericX (C • W) +
        algebraMap K (C • W).toAffine.FunctionField C.t := by
  simp only [changeIsogeny, genericY_def, genericX_def, fieldPullback_algebraMap,
    variableChangeIsogeny_pullback, variableChangePullback_apply, CoordinateRing.mk,
    AdjoinRoot.mk_X, CoordinateRing.variableChangeEquiv_symm_root]
  simp [← IsScalarTower.algebraMap_apply]

/-- The isogeny from a changed model back to the original model acts by the coordinate change
on field points. -/
theorem pointMap_changeIsogeny (P : (C • W).toAffine.Point) :
    (Hom.ofIsogeny (changeIsogeny W C)).pointMap P = Point.addEquivVariableChange W C P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (Hom.pointMap_zero _).trans ((Point.addEquivVariableChange W C).map_zero).symm
  rw [Point.coe_addEquivVariableChange, Point.equivVariableChange_some,
    Hom.pointMap_eq_iff, Hom.tautologicalPoint_ofIsogeny, Isogeny.tautologicalPoint_eq_map_genericPoint,
    genericPoint_eq_some, Point.map_some, Point.equivBaseChangeSelf_some,
    some_sub_baseChange_mem_polePoints_iff, coe_pointEquivDegreeOnePlace_some,
    changeIsogeny_genericX, changeIsogeny_genericY]
  let V := (C • W).toAffine
  let v := (Place.ofPrime K V.FunctionField (CoordinateRing.pointPlace h.1)).valuation
  let alg := algebraMap K V.FunctionField
  let X := genericX V
  let Y := genericY V
  have hx : v (X - alg x) < 1 := valuation_pointPlace_genericX_sub_lt_one V h.1
  have hy : v (Y - alg y) < 1 := valuation_pointPlace_genericY_sub_lt_one V h.1
  have hc (a : K) : v (alg a) ≤ 1 := Valuation.IsTrivialOn.valuation_algebraMap_le_one v a
  have hmul {z : V.FunctionField} (hz : v z < 1) (a : K) : v (alg a * z) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (hc a) zero_le).trans_lt (by simpa using hz)
  have hadd {z w : V.FunctionField} (hz : v z < 1) (hw : v w < 1) : v (z + w) < 1 :=
    (v.map_add _ _).trans_lt (max_lt hz hw)
  constructor
  · change v (alg ((C.u : K) ^ 2) * X + alg C.r - alg ((C.u : K) ^ 2 * x + C.r)) < 1
    rw [map_add, map_mul, show alg ((C.u : K) ^ 2) * X + alg C.r -
      (alg ((C.u : K) ^ 2) * alg x + alg C.r) = alg ((C.u : K) ^ 2) * (X - alg x) by ring]
    exact hmul hx _
  · change v (alg ((C.u : K) ^ 3) * Y + alg ((C.u : K) ^ 2 * C.s) * X + alg C.t -
      alg ((C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t)) < 1
    have hdiff : alg ((C.u : K) ^ 3) * Y + alg ((C.u : K) ^ 2 * C.s) * X + alg C.t -
        alg ((C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t) =
          alg ((C.u : K) ^ 3) * (Y - alg y) + alg ((C.u : K) ^ 2 * C.s) * (X - alg x) := by
      simp only [map_add, map_mul]
      ring
    rw [hdiff]
    exact hadd (hmul hy _) (hmul hx _)

omit [DecidableEq K] in
private theorem projModelPoints_zero :
    (W.projModelPointsEquiv.symm (0 : W.toAffine.Point)).val = W.projModelZero :=
  congrArg Subtype.val
    (W.projModelPointsEquiv.symm_apply_eq.mpr W.projModelPointsEquiv_projModelZero.symm)

omit [DecidableEq K] in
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

private theorem projModelPoints_symm_comp_change (P : (C • W).toAffine.Point) :
    ((C • W).projModelPointsEquiv.symm P).val ≫ (W.projModelVariableChangeIso C).hom =
      (W.projModelPointsEquiv.symm (Point.addEquivVariableChange W C P)).val := by
  rcases P with _ | ⟨x, y, h⟩
  · change ((C • W).projModelPointsEquiv.symm (0 : (C • W).toAffine.Point)).val ≫
      (W.projModelVariableChangeIso C).hom =
        (W.projModelPointsEquiv.symm (Point.addEquivVariableChange W C 0)).val
    rw [(Point.addEquivVariableChange W C).map_zero, projModelPoints_zero, projModelPoints_zero,
      projModelZero_projModelVariableChangeIso_hom]
  · rw [Point.coe_addEquivVariableChange, Point.equivVariableChange_some,
      projModelPoints_some, projModelPoints_some]
    exact W.projModelAffinePoint_projModelVariableChangeIso_hom C h.1

section ModelIso

variable {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
variable (f : weierstrassEllObj W₁ ⟶ weierstrassEllObj W₂)
variable (hf : f.base = 𝟙 (Spec (.of K)))

private def totalIso : W₁.toEllipticCurveGeom.carrier ≅ W₂.toEllipticCurveGeom.carrier := by
  have : IsIso f.base := hf ▸ inferInstanceAs (IsIso (𝟙 (Spec (.of K))))
  have : IsIso f := (EllObj.isIso_iff_isIso_base _ _).mpr ‹_›
  exact ⟨f.total, (inv f).total, by
    change (f ≫ inv f).total = EllObj.Hom.total (𝟙 (weierstrassEllObj W₁))
    rw [IsIso.hom_inv_id], by
    change (inv f ≫ f).total = EllObj.Hom.total (𝟙 (weierstrassEllObj W₂))
    rw [IsIso.inv_hom_id]⟩

private abbrev modelIso :=
  W₁.toEllipticCurveGeomIso.symm ≪≫ totalIso f hf ≪≫ W₂.toEllipticCurveGeomIso

include hf in
/-- A morphism over the identity between Weierstrass models is a coordinate change, and its
degree-one isogeny sends the pulled-back point to the original point. -/
theorem exists_degreeOne_isogeny_of_modelIso :
    ∃ φ : Isogeny W₁ W₂, φ.degree = 1 ∧
      ∀ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W₂.toEllipticCurveGeom.structureMap,
        (Hom.ofIsogeny φ).pointMap
          (W₁.toEllipticCurveGeomPointsMulEquiv
            (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total P)).toAdd =
          (W₂.toEllipticCurveGeomPointsMulEquiv P).toAdd := by
  let e := modelIso f hf
  let m : W₁.toEllipticCurveGeom.carrier ⟶ W₂.toEllipticCurveGeom.carrier := f.total
  have hfOver : m ≫ W₂.toEllipticCurveGeom.structureMap = W₁.toEllipticCurveGeom.structureMap := by
    have h : m ≫ W₂.toEllipticCurveGeom.structureMap =
        W₁.toEllipticCurveGeom.structureMap ≫ f.base := f.total_structureMap
    exact h.trans ((congrArg (W₁.toEllipticCurveGeom.structureMap ≫ ·) hf).trans
      (Category.comp_id _))
  have hfZero : W₁.toEllipticCurveGeom.zero ≫ m = W₂.toEllipticCurveGeom.zero := by
    have h : W₁.toEllipticCurveGeom.zero ≫ m = f.base ≫ W₂.toEllipticCurveGeom.zero :=
      f.zero_total
    exact h.trans ((congrArg (· ≫ W₂.toEllipticCurveGeom.zero) hf).trans
      (Category.id_comp _))
  have he : e.hom ≫ W₂.projModelOver = W₁.projModelOver := by
    change (W₁.toEllipticCurveGeomIso.inv ≫ m ≫ W₂.toEllipticCurveGeomIso.hom) ≫
      W₂.projModelOver = _
    simp only [Category.assoc, toEllipticCurveGeomIso_hom_projModelOver, hfOver]
    rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
  have he₀ : W₁.projModelZero ≫ e.hom = W₂.projModelZero := by
    change W₁.projModelZero ≫ (W₁.toEllipticCurveGeomIso.inv ≫ m ≫
      W₂.toEllipticCurveGeomIso.hom) = _
    rw [← zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hfZero,
      zero_toEllipticCurveGeomIso_hom]
  obtain ⟨C, ⟨hC, heC⟩, -⟩ :=
    existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom e he he₀
  subst W₁
  rw [eqToHom_refl, Category.id_comp] at heC
  refine ⟨changeIsogeny W₂ C, degree_variableChangeIsogeny _ _, ?_⟩
  intro P
  let Q : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C • W₂).toEllipticCurveGeom.structureMap :=
    EllipticCurveGeom.pointsPullback f.isPullback f.zero_total P
  let P₀ := (W₂.toEllipticCurveGeomPointsMulEquiv P).toAdd
  let eQ := (C • W₂).toEllipticCurveGeomPointsMulEquiv
  let Q₀ := (eQ Q).toAdd
  have hp := W₂.toEllipticCurveGeomPointsMulEquiv_symm_apply_left (.ofAdd P₀)
  simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, P₀] at hp
  have hinv : eQ.symm (.ofAdd Q₀) = Q := eQ.symm_apply_apply Q
  have hq := (C • W₂).toEllipticCurveGeomPointsMulEquiv_symm_apply_left (.ofAdd Q₀)
  change (eQ.symm (.ofAdd Q₀)).left = ((C • W₂).projModelPointsEquiv.symm Q₀).val ≫
    (C • W₂).toEllipticCurveGeomIso.inv at hq
  rw [hinv] at hq
  have hcomp : Q.left ≫ m = P.left :=
    (EllipticCurveGeom.pointsPullback_left_comp f.isPullback f.zero_total P).trans
      ((congrArg (· ≫ P.left) hf).trans (Category.id_comp _))
  have hpts : ((C • W₂).projModelPointsEquiv.symm Q₀).val ≫ e.hom =
      (W₂.projModelPointsEquiv.symm P₀).val := by
    change ((C • W₂).projModelPointsEquiv.symm Q₀).val ≫
      ((C • W₂).toEllipticCurveGeomIso.inv ≫ m ≫ W₂.toEllipticCurveGeomIso.hom) = _
    rw [← Category.assoc, ← hq, ← Category.assoc, hcomp, hp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (Hom.ofIsogeny (changeIsogeny W₂ C)).pointMap Q₀ = P₀
  rw [pointMap_changeIsogeny]
  apply W₂.projModelPointsEquiv.symm.injective
  apply Subtype.ext
  rw [heC, projModelPoints_symm_comp_change] at hpts
  exact hpts

omit [DecidableEq K] in
include hf in
/-- Geometrically isomorphic pointed models have the same `j`-invariant. -/
theorem j_eq_of_modelHom : W₁.j = W₂.j := by
  let e := totalIso f hf
  have he : e.hom ≫ W₂.toEllipticCurveGeom.structureMap = W₁.toEllipticCurveGeom.structureMap :=
    f.total_structureMap.trans
      ((congrArg (W₁.toEllipticCurveGeom.structureMap ≫ ·) hf).trans (Category.comp_id _))
  have h₀ : W₁.toEllipticCurveGeom.zero ≫ e.hom = W₂.toEllipticCurveGeom.zero :=
    f.zero_total.trans
      ((congrArg (· ≫ W₂.toEllipticCurveGeom.zero) hf).trans (Category.id_comp _))
  have hj := W₂.toEllipticCurveGeom.j_eq_of_iso e he h₀
  rw [j_toEllipticCurveGeom, j_toEllipticCurveGeom] at hj
  exact (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.injective hj

omit [DecidableEq K] in
/-- Over an algebraically closed field, equality of `j` gives a morphism of the two models
over the identity. -/
theorem exists_modelHom_of_j_eq [IsAlgClosed K] (hj : W₁.j = W₂.j) :
    ∃ g : weierstrassEllObj W₁ ⟶ weierstrassEllObj W₂, g.base = 𝟙 (Spec (.of K)) := by
  obtain ⟨C, hC⟩ := W₂.exists_variableChange_of_j_eq W₁ hj.symm
  subst W₁
  let e := (C • W₂).toEllipticCurveGeomIso ≪≫ W₂.projModelVariableChangeIso C ≪≫
    W₂.toEllipticCurveGeomIso.symm
  have hInvOver : W₂.toEllipticCurveGeomIso.inv ≫ W₂.toEllipticCurveGeom.structureMap =
      W₂.projModelOver := by rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
  have hInvZero : W₂.projModelZero ≫ W₂.toEllipticCurveGeomIso.inv = W₂.toEllipticCurveGeom.zero :=
    (cancel_mono W₂.toEllipticCurveGeomIso.hom).mp (by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_toEllipticCurveGeomIso_hom])
  have he : e.hom ≫ W₂.toEllipticCurveGeom.structureMap = (C • W₂).toEllipticCurveGeom.structureMap := by
    simp [e, hInvOver, projModelVariableChangeIso_hom_projModelOver]
  have h₀ : (C • W₂).toEllipticCurveGeom.zero ≫ e.hom = W₂.toEllipticCurveGeom.zero := by
    simp [e, projModelZero_projModelVariableChangeIso_hom, hInvZero, ← Category.assoc]
  have : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  have hpb : IsPullback e.hom (C • W₂).toEllipticCurveGeom.structureMap
      W₂.toEllipticCurveGeom.structureMap (𝟙 (Spec (.of K))) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  exact ⟨⟨𝟙 _, Category.id_comp _, e.hom, hpb, h₀.trans (Category.id_comp _).symm⟩, rfl⟩

variable [IsSepClosed K] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0)

include hf in
/-- The value of the Weil pairing on a full level structure is invariant under isomorphism
of its elliptic curve over the given field. -/
theorem fullLevelWeilPairing_map
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W₂))) :
    fullLevelWeilPairing W₁ N hN ((ModuliProblem.gamma (Spec (.of K)) N).map f.op β) =
      fullLevelWeilPairing W₂ N hN β := by
  obtain ⟨φ, hφ, hpoints⟩ := exists_degreeOne_isogeny_of_modelIso f hf
  let α := (ModuliProblem.gamma (Spec (.of K)) N).map f.op β
  let a := fullLevelEquivBasis W₁ N hN α
  let b := fullLevelEquivBasis W₂ N hN β
  have hi (i : Fin 2) : (Hom.ofIsogeny φ).pointMap (a i).val = (b i).val := by
    change (Hom.ofIsogeny φ).pointMap (fullLevelEquivBasis W₁ N hN α i).val =
      (fullLevelEquivBasis W₂ N hN β i).val
    rw [fullLevelEquivBasis_apply, fullLevelEquivBasis_apply]
    dsimp only [α]
    rw [ModuliProblem.gammaEquiv_map, MonoidHom.comp_apply]
    exact hpoints _
  change weilPairingBilin W₁ N hN (a 0) (a 1) = weilPairingBilin W₂ N hN (b 0) (b 1)
  simp only [weilPairingBilin_apply]
  have h := φ.weilPairing_eq_degree_nsmul_weilPairing N hN (hi 0) (hi 1)
  rw [hφ, one_nsmul] at h
  exact h.symm

end ModelIso

#print axioms fullLevelWeilPairing_map

end

end IgusaPrincipalMass
