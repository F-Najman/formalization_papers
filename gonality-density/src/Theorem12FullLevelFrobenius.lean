import IgusaPrincipalMassPairingInvariant
import IgusaPrincipalMassQuotient
import Mathlib.LinearAlgebra.Basis.SMul
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing

/-!
# Second Frobenius on oriented supersingular full level

The second relative Frobenius carries the Weil pairing to its `p²`-multiple.
Multiplying the second vector by the inverse of `p²` restores the prescribed
pairing. On a supersingular curve the restored basis is carried by a degree-one
isogeny to the basis obtained by multiplying the first vector by `p` and the
second by its inverse modulo the level.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open NajmanSupersingular IgusaPrincipalMass

namespace Theorem12FullLevel

noncomputable section

section IsogenyComparison

universe u

variable {K : Type u} [Field K] [DecidableEq K]

section ProjectivePoints

variable (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)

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

end ProjectivePoints

private theorem modelHom_of_variableChange (U : WeierstrassCurve K) [U.IsElliptic]
    (C : VariableChange K) :
    ∃ f : weierstrassEllObj (C • U) ⟶ weierstrassEllObj U, f.base = 𝟙 (Spec (.of K)) ∧
      ∀ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk U.toEllipticCurveGeom.structureMap,
        (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ (inv_smul_smul C U.toAffine))).pointMap
          (((C • U).toEllipticCurveGeomPointsMulEquiv
            (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total P)).toAdd) =
          (U.toEllipticCurveGeomPointsMulEquiv P).toAdd := by
  let e := (C • U).toEllipticCurveGeomIso ≪≫ U.projModelVariableChangeIso C ≪≫
    U.toEllipticCurveGeomIso.symm
  have hInvOver : U.toEllipticCurveGeomIso.inv ≫ U.toEllipticCurveGeom.structureMap =
      U.projModelOver := by rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
  have hInvZero : U.projModelZero ≫ U.toEllipticCurveGeomIso.inv = U.toEllipticCurveGeom.zero :=
    (cancel_mono U.toEllipticCurveGeomIso.hom).mp (by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_toEllipticCurveGeomIso_hom])
  have he : e.hom ≫ U.toEllipticCurveGeom.structureMap = (C • U).toEllipticCurveGeom.structureMap := by
    simp [e, hInvOver, projModelVariableChangeIso_hom_projModelOver]
  have h₀ : (C • U).toEllipticCurveGeom.zero ≫ e.hom = U.toEllipticCurveGeom.zero := by
    simp [e, projModelZero_projModelVariableChangeIso_hom, hInvZero, ← Category.assoc]
  have : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  have hpb : IsPullback e.hom (C • U).toEllipticCurveGeom.structureMap
      U.toEllipticCurveGeom.structureMap (𝟙 (Spec (.of K))) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  let f : weierstrassEllObj (C • U) ⟶ weierstrassEllObj U :=
    ⟨𝟙 _, Category.id_comp _, e.hom, hpb, h₀.trans (Category.id_comp _).symm⟩
  refine ⟨f, rfl, fun P ↦ ?_⟩
  let Q : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C • U).toEllipticCurveGeom.structureMap :=
    EllipticCurveGeom.pointsPullback f.isPullback f.zero_total P
  let P₀ := (U.toEllipticCurveGeomPointsMulEquiv P).toAdd
  let eQ := (C • U).toEllipticCurveGeomPointsMulEquiv
  let Q₀ := (eQ Q).toAdd
  have hp := U.toEllipticCurveGeomPointsMulEquiv_symm_apply_left (.ofAdd P₀)
  simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, P₀] at hp
  have hinv : eQ.symm (.ofAdd Q₀) = Q := eQ.symm_apply_apply Q
  have hq := (C • U).toEllipticCurveGeomPointsMulEquiv_symm_apply_left (.ofAdd Q₀)
  change (eQ.symm (.ofAdd Q₀)).left = ((C • U).projModelPointsEquiv.symm Q₀).val ≫
    (C • U).toEllipticCurveGeomIso.inv at hq
  rw [hinv] at hq
  have hcomp : Q.left ≫ e.hom = P.left := by
    have h := EllipticCurveGeom.pointsPullback_left_comp f.isPullback f.zero_total P
    change Q.left ≫ e.hom = (𝟙 (Spec (.of K))) ≫ P.left at h
    simpa only [Category.id_comp] using h
  have hpts : ((C • U).projModelPointsEquiv.symm Q₀).val ≫
      (U.projModelVariableChangeIso C).hom = (U.projModelPointsEquiv.symm P₀).val := by
    have hh : ((C • U).projModelPointsEquiv.symm Q₀).val ≫
        ((C • U).toEllipticCurveGeomIso.inv ≫ e.hom ≫ U.toEllipticCurveGeomIso.hom) =
          (U.projModelPointsEquiv.symm P₀).val := by
      rw [← Category.assoc, ← hq, ← Category.assoc, hcomp, hp, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    simpa [e] using hh
  change (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ (inv_smul_smul C U.toAffine))).pointMap Q₀ = P₀
  rw [IgusaPrincipalMass.pointMap_changeIsogeny]
  apply U.projModelPointsEquiv.symm.injective
  apply Subtype.ext
  exact (projModelPoints_symm_comp_change U C Q₀).symm.trans hpts

private theorem modelHom_of_degreeOne {U V : WeierstrassCurve K} [U.IsElliptic] [V.IsElliptic]
    (a : Isogeny V.toAffine U.toAffine) (ha : a.degree = 1) :
    ∃ f : weierstrassEllObj V ⟶ weierstrassEllObj U, f.base = 𝟙 (Spec (.of K)) ∧
      ∀ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk U.toEllipticCurveGeom.structureMap,
        (Hom.ofIsogeny a).pointMap
          ((V.toEllipticCurveGeomPointsMulEquiv
            (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total P)).toAdd) =
          (U.toEllipticCurveGeomPointsMulEquiv P).toAdd := by
  obtain ⟨C, hC, rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one a ha
  have hV : V = C⁻¹ • U := by
    change V.toAffine = C⁻¹ • U.toAffine
    rw [← hC, inv_smul_smul]
  subst V
  simpa only [inv_inv] using modelHom_of_variableChange U C⁻¹

end IsogenyComparison

variable {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K]
variable (p : ℕ) [ExpChar K p] [PerfectRing K p]
variable (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) [NeZero N]
variable (hN : (N : K) ≠ 0)

private abbrev Twist := W.map (iterateFrobenius K p 2)
private abbrev Torsion (E : WeierstrassCurve K) :=
  AddSubgroup.torsionBy E.toAffine.Point (N : ℤ)
private abbrev Basis (E : WeierstrassCurve K) := Module.Basis (Fin 2) (ZMod N) (Torsion N E)

private def twistTorsion : Torsion N W ≃ₗ[ZMod N] Torsion N (Twist p W) := by
  let f := iterateFrobenius K p 2
  let e := Point.mapAlongAddEquiv (W := W) f (iterateFrobeniusEquiv K p 2).bijective
  let a : Torsion N W ≃+ Torsion N (Twist p W) :=
    AddEquiv.ofBijective (W.torsionMapAlong f (N : ℤ)) ⟨W.torsionMapAlong_injective f _, by
      intro Q
      obtain ⟨P, hP⟩ := e.surjective Q.val
      have hPN : (N : ℤ) • P = 0 := e.injective (by
        rw [map_zsmul, hP, map_zero]
        exact Q.property)
      exact ⟨⟨P, hPN⟩, Subtype.ext (by
        change (W.torsionMapAlong f (N : ℤ) ⟨P, hPN⟩).val = Q.val
        rw [coe_torsionMapAlong_apply]
        exact hP)⟩⟩
  exact { a with map_smul' := ZMod.map_smul a }

/-- The basis obtained by taking the `p²)-th powers of the coordinates. -/
def frobeniusBasis (b : Basis N W) : Basis N (Twist p W) :=
  b.map (twistTorsion p W N)

omit [IsSepClosed K] [W.IsElliptic] [NeZero N] in
private theorem frobeniusBasis_apply (b : Basis N W) (i : Fin 2) :
    (frobeniusBasis p W N b i).val =
      Point.mapAlong (iterateFrobenius K p 2) (iterateFrobenius K p 2).injective (b i).val := by
  rw [frobeniusBasis, Module.Basis.map_apply]
  exact coe_torsionMapAlong_apply W _ _ _

omit [DecidableEq K] [PerfectRing K p] [IsSepClosed K] [NeZero N] in
private theorem characteristic_coprime (hN : (N : K) ≠ 0) : p.Coprime N := by
  cases ‹ExpChar K p› with
  | zero => exact Nat.coprime_one_left _
  | prime hp =>
    exact hp.coprime_iff_not_dvd.mpr fun hd ↦ hN ((CharP.cast_eq_zero_iff K p N).mpr hd)

private def scalarUnit := ZMod.unitOfCoprime p (characteristic_coprime p N hN)

private def normalizeWeights : Fin 2 → (ZMod N)ˣ := ![1, (scalarUnit p N hN ^ 2)⁻¹]

private def scalarWeights : Fin 2 → (ZMod N)ˣ :=
  ![scalarUnit p N hN, (scalarUnit p N hN)⁻¹]

/-- Twisted second Frobenius on full bases with a prescribed Weil pairing. -/
def normalizedFrobeniusBasis (b : Basis N W) : Basis N (Twist p W) :=
  (frobeniusBasis p W N b).unitsSMul (normalizeWeights p N hN)

/-- The scalar diamond on the prescribed Weil-pairing fibre. The second vector is
rescaled by the inverse of the characteristic modulo the level. -/
def normalizedScalarBasis (b : Basis N W) : Basis N W :=
  b.unitsSMul (scalarWeights p N hN)

private theorem frobeniusBasis_pairing (b : Basis N W) :
    weilPairingBilin (Twist p W) N hN (frobeniusBasis p W N b 0) (frobeniusBasis p W N b 1)
      = ((p : ZMod N) ^ 2) • weilPairingBilin W N hN (b 0) (b 1) := by
  simp only [weilPairingBilin_apply]
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  let F := iterateRelativeFrobeniusIsogeny p W.toAffine 2
  have happ (i : Fin 2) : (Hom.ofIsogeny F).pointMap (b i).val =
      (frobeniusBasis p W N b i).val := by
    rw [frobeniusBasis_apply]
    exact pointMap_iterateRelativeFrobeniusIsogeny p W.toAffine 2 _
  simpa only [F, degree_iterateRelativeFrobeniusIsogeny] using
    F.weilPairing_eq_degree_nsmul_weilPairing N hN (happ 0) (happ 1)

/-- The inverse-square twist restores the same Weil-pairing value after Frobenius. -/
theorem normalizedFrobeniusBasis_pairing (b : Basis N W) :
    weilPairingBilin (Twist p W) N hN
        (normalizedFrobeniusBasis p W N hN b 0) (normalizedFrobeniusBasis p W N hN b 1) =
      weilPairingBilin W N hN (b 0) (b 1) := by
  simp only [normalizedFrobeniusBasis, Module.Basis.unitsSMul_apply, normalizeWeights,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, Units.smul_def, map_smul,
    frobeniusBasis_pairing, ← mul_smul]
  rw [← ZMod.coe_unitOfCoprime p (characteristic_coprime p N hN)]
  change (↑((scalarUnit p N hN ^ 2)⁻¹ * (scalarUnit p N hN ^ 2)) : ZMod N) • _ = _
  rw [inv_mul_cancel, Units.val_one, one_smul]

omit [PerfectRing K p] in
/-- The diagonal scaling preserves the original Weil-pairing value. -/
theorem normalizedScalarBasis_pairing (b : Basis N W) :
    weilPairingBilin W N hN
        (normalizedScalarBasis p W N hN b 0) (normalizedScalarBasis p W N hN b 1) =
      weilPairingBilin W N hN (b 0) (b 1) := by
  simp only [normalizedScalarBasis, Module.Basis.unitsSMul_apply, scalarWeights,
    Matrix.cons_val_zero, Matrix.cons_val_one, Units.smul_def, map_smul, LinearMap.smul_apply]
  rw [← mul_smul]
  change (↑((scalarUnit p N hN)⁻¹ * scalarUnit p N hN) : ZMod N) • _ = _
  rw [inv_mul_cancel, Units.val_one, one_smul]

omit [IsSepClosed K] in
/-- At every supersingular full basis, a degree-one isogeny identifies the twisted
second Frobenius with the normalized scalar diamond. The one isogeny works for
both basis vectors and for every prescribed pairing value. -/
theorem exists_degreeOne_normalizedFrobenius_eq_normalizedScalar
    (hW : W.IsSupersingular p) :
    ∃ a : Isogeny (Twist p W).toAffine W.toAffine, a.degree = 1 ∧
      ∀ (b : Basis N W) (i : Fin 2), (Hom.ofIsogeny a).pointMap
        (normalizedFrobeniusBasis p W N hN b i).val =
        (normalizedScalarBasis p W N hN b i).val := by
  obtain ⟨a, ha, hc⟩ :=
    NajmanSupersingular.exists_degreeOne_comp_secondFrobenius p W hW
  refine ⟨a, ha, fun b i ↦ ?_⟩
  have hi : (Hom.ofIsogeny a).pointMap (frobeniusBasis p W N b i).val =
      (((scalarUnit p N hN : (ZMod N)ˣ) • b i : Torsion N W)).val := by
    rw [frobeniusBasis_apply, ← pointMap_iterateRelativeFrobeniusIsogeny, ← Hom.comp_pointMap,
      Hom.ofIsogeny_comp_ofIsogeny, hc, ofIsogeny_mulByIntIsogeny, Hom.zsmul_pointMap,
      Hom.id_pointMap, natCast_zsmul, Units.smul_def, scalarUnit, ZMod.coe_unitOfCoprime,
      Nat.cast_smul_eq_nsmul]
    rfl
  simp only [normalizedFrobeniusBasis, normalizedScalarBasis, Module.Basis.unitsSMul_apply]
  have hmap (c : (ZMod N)ˣ) :
      (Hom.ofIsogeny a).pointMap ((c • frobeniusBasis p W N b i : Torsion N (Twist p W)).val) =
        ((c * scalarUnit p N hN) • b i : Torsion N W).val := by
    rw [mul_smul]
    have hcast : ∀ (E : WeierstrassCurve K) (P : Torsion N E),
        c • P = (c : ZMod N).val • P := by
      intro E P
      rw [Units.smul_def, ← Nat.cast_smul_eq_nsmul (R := ZMod N), ZMod.natCast_zmod_val]
    rw [hcast, hcast]
    change (Hom.ofIsogeny a).pointMap ((c : ZMod N).val • (frobeniusBasis p W N b i).val) =
      (c : ZMod N).val • ((scalarUnit p N hN) • b i : Torsion N W).val
    rw [← natCast_zsmul, Hom.pointMap_zsmul, natCast_zsmul, hi]
  rw [hmap]
  congr 2
  fin_cases i
  · simp [normalizeWeights, scalarWeights]
  · change (scalarUnit p N hN ^ 2)⁻¹ * scalarUnit p N hN = (scalarUnit p N hN)⁻¹
    group

/-- Normalized Frobenius on the actual full-level structures with pairing `ζ`. -/
def normalizedFrobeniusLevel {ζ : Additive (rootsOfUnity N K)}
    (α : IgusaPrincipalMass.OrientedLevel W N hN ζ) :
    IgusaPrincipalMass.OrientedLevel (Twist p W) N hN ζ := by
  let e := IgusaPrincipalMass.fullLevelEquivBasis (Twist p W) N hN
  let b := IgusaPrincipalMass.fullLevelEquivBasis W N hN α.val
  refine ⟨e.symm (normalizedFrobeniusBasis p W N hN b), ?_⟩
  change weilPairingBilin (Twist p W) N hN
    (e (e.symm _) 0) (e (e.symm _) 1) = ζ
  rw [Equiv.apply_symm_apply, normalizedFrobeniusBasis_pairing]
  exact α.property

/-- The normalized scalar diamond on the actual full-level structures with pairing `ζ`. -/
def normalizedScalarLevel {ζ : Additive (rootsOfUnity N K)}
    (α : IgusaPrincipalMass.OrientedLevel W N hN ζ) :
    IgusaPrincipalMass.OrientedLevel W N hN ζ := by
  let e := IgusaPrincipalMass.fullLevelEquivBasis W N hN
  refine ⟨e.symm (normalizedScalarBasis p W N hN (e α.val)), ?_⟩
  change weilPairingBilin W N hN (e (e.symm _) 0) (e (e.symm _) 1) = ζ
  rw [Equiv.apply_symm_apply, normalizedScalarBasis_pairing]
  exact α.property

/-- A single degree-one comparison identifies twisted Frobenius and the scalar
operator on the two generators of every actual full-level structure with pairing `ζ`. -/
theorem exists_degreeOne_normalizedFrobeniusLevel_eq_normalizedScalarLevel
    (hW : W.IsSupersingular p) :
    ∃ a : Isogeny (Twist p W).toAffine W.toAffine, a.degree = 1 ∧
      ∀ {ζ : Additive (rootsOfUnity N K)}
        (α : IgusaPrincipalMass.OrientedLevel W N hN ζ) (i : Fin 2),
        (Hom.ofIsogeny a).pointMap
          (IgusaPrincipalMass.fullLevelEquivBasis (Twist p W) N hN
            (normalizedFrobeniusLevel p W N hN α).val i).val =
          (IgusaPrincipalMass.fullLevelEquivBasis W N hN
            (normalizedScalarLevel p W N hN α).val i).val := by
  obtain ⟨a, ha, hc⟩ := exists_degreeOne_normalizedFrobenius_eq_normalizedScalar p W N hN hW
  refine ⟨a, ha, fun α i ↦ ?_⟩
  simpa only [normalizedFrobeniusLevel, normalizedScalarLevel, Equiv.apply_symm_apply]
    using hc (IgusaPrincipalMass.fullLevelEquivBasis W N hN α.val) i

/-- At each geometric supersingular full level, the normalized second Frobenius
and normalized scalar diamond give the same point on the actual fine modular scheme. -/
theorem classify_normalizedFrobeniusLevel_eq_normalizedScalarLevel
    [IsAlgClosed K] (hlevel : 3 ≤ N) (hW : W.IsSupersingular p)
    {ζ : Additive (rootsOfUnity N K)}
    (α : OrientedLevel W N hN ζ) :
    classifyFullLevel (normalizedFrobeniusLevel p W N hN α).val =
      classifyFullLevel (normalizedScalarLevel p W N hN α).val := by
  obtain ⟨a, ha, hc⟩ :=
    exists_degreeOne_normalizedFrobeniusLevel_eq_normalizedScalarLevel p W N hN hW
  obtain ⟨f, hf, hpoints⟩ := modelHom_of_degreeOne a ha
  have hi : Function.Injective (Hom.ofIsogeny a).pointMap := by
    intro P Q h
    have h' := congrArg (Hom.ofIsogeny a.dual).pointMap h
    simpa only [pointMap_dual_pointMap, ha, one_nsmul] using h'
  rw [← Category.id_comp (classifyFullLevel (normalizedScalarLevel p W N hN α).val)]
  apply (classifyFullLevel_eq_iff hN hlevel rfl rfl _ _ _).mpr
  refine ⟨f, hf, ?_⟩
  let β := (normalizedScalarLevel p W N hN α).val
  let frobeniusLevel := (normalizedFrobeniusLevel p W N hN α).val
  let δ := (ModuliProblem.gamma (Spec (.of K)) N).map f.op β
  let e := fullLevelEquivBasis (Twist p W) N hN
  change δ = frobeniusLevel
  apply e.injective
  ext i
  apply hi
  change (Hom.ofIsogeny a).pointMap (e δ i).val = (Hom.ofIsogeny a).pointMap (e frobeniusLevel i).val
  rw [hc α i]
  change (Hom.ofIsogeny a).pointMap (fullLevelEquivBasis (Twist p W) N hN δ i).val =
    (fullLevelEquivBasis W N hN β i).val
  rw [fullLevelEquivBasis_apply, fullLevelEquivBasis_apply]
  dsimp only [δ]
  rw [ModuliProblem.gammaEquiv_map, MonoidHom.comp_apply]
  exact hpoints _

#print axioms normalizedFrobeniusBasis_pairing
#print axioms normalizedScalarBasis_pairing
#print axioms exists_degreeOne_normalizedFrobenius_eq_normalizedScalar
#print axioms exists_degreeOne_normalizedFrobeniusLevel_eq_normalizedScalarLevel
#print axioms classify_normalizedFrobeniusLevel_eq_normalizedScalarLevel

end

end Theorem12FullLevel
