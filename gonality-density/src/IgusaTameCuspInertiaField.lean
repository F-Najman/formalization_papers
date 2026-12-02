import IgusaTameAction
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Naive

/-! # Field automorphisms and actual full-level classifying points -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory MonObj IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve WeierstrassCurve.Affine IgusaPrincipalMass IgusaTameAction
open scoped MatrixGroups

namespace IgusaTameCuspInertia

noncomputable section

universe u

variable {K F L : Type u} [Field K] [Field F] [Field L] [Algebra F L]

attribute [local instance] Classical.decEq

abbrev fieldModel (W : WeierstrassCurve F) [W.IsElliptic] (b : Spec (.of F) ⟶ Spec (.of K)) :
    EllObj (Spec (.of K)) :=
  EllObj.mk (Spec (.of F)) b W.toEllipticCurveGeom

abbrev extBase : Spec (.of L) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F L))

abbrev autBase (σ : L →ₐ[F] L) : Spec (.of L) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom σ.toRingHom)

private theorem autBase_comp_extBase (σ : L →ₐ[F] L) :
    autBase σ ≫ (extBase : Spec (.of L) ⟶ Spec (.of F)) = extBase := by
  rw [autBase, extBase, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext σ.commutes))

variable (W : WeierstrassCurve F) [W.IsElliptic]

abbrev extensionModel (b : Spec (.of F) ⟶ Spec (.of K)) :=
  fieldModel (W.baseChange L) (extBase ≫ b)

private def extensionToModel (b : Spec (.of F) ⟶ Spec (.of K)) :
    extensionModel (L := L) W b ⟶ fieldModel W b :=
  { base := extBase
    base_structureMap := rfl
    total := (W.baseChange L).toEllipticCurveGeomIso.hom ≫
      W.projModelBaseChange (algebraMap F L) ≫ W.toEllipticCurveGeomIso.inv
    isPullback := W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap F L)
    zero_total := W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap F L) }

/-- The actual map of the base-changed family over a coefficient automorphism
that fixes the field of definition of the equation. -/
def extensionAut (b : Spec (.of F) ⟶ Spec (.of K)) (σ : L →ₐ[F] L) :
    extensionModel (L := L) W b ⟶ extensionModel (L := L) W b :=
  EllObj.Hom.lift (extensionToModel W b) (extensionToModel W b) (autBase σ)
    (autBase_comp_extBase σ)

private theorem projectivePoint_map_comp (σ : L →ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    ((W.baseChange L).projModelPointsEquiv.symm (Point.map σ P)).val ≫
      W.projModelBaseChange (algebraMap F L) =
    autBase σ ≫ ((W.baseChange L).projModelPointsEquiv.symm P).val ≫
      W.projModelBaseChange (algebraMap F L) := by
  cases P with
  | zero =>
    have hzero : ((W.baseChange L).projModelPointsEquiv.symm 0).val =
        (W.baseChange L).projModelZero :=
      congrArg Subtype.val ((W.baseChange L).projModelPointsEquiv.symm_apply_eq.mpr
        (W.baseChange L).projModelPointsEquiv_projModelZero.symm)
    change ((W.baseChange L).projModelPointsEquiv.symm 0).val ≫ _ =
      autBase σ ≫ ((W.baseChange L).projModelPointsEquiv.symm 0).val ≫ _
    rw [hzero]
    have hz := W.projModelZero_projModelBaseChange (algebraMap F L)
    exact hz.trans (by
      change extBase ≫ W.projModelZero =
        autBase σ ≫ ((W.map (algebraMap F L)).projModelZero ≫ W.projModelBaseChange (algebraMap F L))
      rw [hz, ← Category.assoc, autBase_comp_extBase])
  | some x y h =>
    rw [Point.map_some]
    have h' : (W.map (algebraMap F L)).toAffine.Nonsingular (σ x) (σ y) :=
      (W.toAffine.baseChange_nonsingular σ.injective ..).mpr h
    have h'' : (W.map (algebraMap F L)).toAffine.Nonsingular x y := h
    change ((W.map (algebraMap F L)).projModelPointsEquiv.symm (.some (σ x) (σ y) h')).val ≫
      W.projModelBaseChange (algebraMap F L) =
      autBase σ ≫ ((W.map (algebraMap F L)).projModelPointsEquiv.symm (.some x y h'')).val ≫
        W.projModelBaseChange (algebraMap F L)
    rw [W.projModelPointsEquiv_symm_some_projModelBaseChange (algebraMap F L) h',
      W.projModelPointsEquiv_symm_some_projModelBaseChange (algebraMap F L) h'',
      autBase, SpecMap_projModelPoint]
    apply (projModelPoint_eq_projModelPoint_iff_of_apply_eq (by simp)).mpr
    refine ⟨(RingHom.ext σ.commutes).symm, ?_⟩
    ext i
    fin_cases i <;> simp

/-- Pulling a section back along the coefficient map sends its affine coordinates through
that map. -/
theorem pointsPullback_extensionAut (b : Spec (.of F) ⟶ Spec (.of K))
    (σ : L →ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    let f := extensionAut W b σ
    let e := (W.baseChange L).toEllipticCurveGeomPointsMulEquiv
    EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
      (e.symm (Multiplicative.ofAdd P)) =
        e.symm (Multiplicative.ofAdd (Point.map σ P)) := by
  dsimp only
  let f := extensionAut W b σ
  let s := extensionToModel (L := L) W b
  let e := (W.baseChange L).toEllipticCurveGeomPointsMulEquiv
  let A := e.symm (Multiplicative.ofAdd P)
  let B := e.symm (Multiplicative.ofAdd (Point.map σ P))
  have hs : f.total ≫ s.total = s.total :=
    EllObj.Hom.lift_total_total _ _ _ _
  have hx : B.left ≫ s.total = autBase σ ≫ A.left ≫ s.total := by
    change (e.symm (Multiplicative.ofAdd (Point.map σ P))).left ≫ _ =
      autBase σ ≫ (e.symm (Multiplicative.ofAdd P)).left ≫ _
    rw [toEllipticCurveGeomPointsMulEquiv_symm_apply_left,
      toEllipticCurveGeomPointsMulEquiv_symm_apply_left]
    simp only [s, extensionToModel, Category.assoc, Iso.inv_hom_id_assoc, toAdd_ofAdd]
    let r : Spec (.of L) ⟶ (W.baseChange L).projModel :=
      ((W.baseChange L).projModelPointsEquiv.symm (Point.map σ P)).val
    let l : Spec (.of L) ⟶ (W.baseChange L).projModel :=
      ((W.baseChange L).projModelPointsEquiv.symm P).val
    let m := W.projModelBaseChange (algebraMap F L)
    let inv := W.toEllipticCurveGeomIso.inv
    change r ≫ m ≫ inv = autBase σ ≫ l ≫ m ≫ inv
    have hh : r ≫ m = autBase σ ≫ l ≫ m := projectivePoint_map_comp W σ P
    calc
      r ≫ m ≫ inv = (r ≫ m) ≫ inv := (Category.assoc r m inv).symm
      _ = (autBase σ ≫ l ≫ m) ≫ inv := congrArg (· ≫ inv) hh
      _ = _ := (Category.assoc (autBase σ) (l ≫ m) inv).trans
        (congrArg (autBase σ ≫ ·) (Category.assoc l m inv))
  change EllipticCurveGeom.pointsPullback f.isPullback f.zero_total A = B
  symm
  apply (EllipticCurveGeom.eq_pointsPullback_iff f.isPullback f.zero_total).mpr
  apply s.isPullback.hom_ext
  · rw [Category.assoc, hs, Category.assoc]
    exact hx
  · have hb : B.left ≫ (W.baseChange L).toEllipticCurveGeom.structureMap = 𝟙 _ := B.w
    have ha : A.left ≫ (W.baseChange L).toEllipticCurveGeom.structureMap = 𝟙 _ := A.w
    change (B.left ≫ f.total) ≫ (W.baseChange L).toEllipticCurveGeom.structureMap =
      (autBase σ ≫ A.left) ≫ (W.baseChange L).toEllipticCurveGeom.structureMap
    rw [Category.assoc, f.total_structureMap, ← Category.assoc, hb, Category.id_comp,
      Category.assoc, ha]
    exact (Category.comp_id (autBase σ)).symm

variable {N : ℕ} [NeZero N]

abbrev affineMarkingType (b : Spec (.of F) ⟶ Spec (.of K)) :=
  (ModuliProblem.gamma (Spec (.of K)) N).obj (op (extensionModel (L := L) W b))

/-- An injective affine torsion marking gives an actual point of the full-level moduli. -/
def affineMarking (b : Spec (.of F) ⟶ Spec (.of K)) (hN : (N : L) ≠ 0)
    (φ : ZMod N × ZMod N →+ (W.baseChange L).toAffine.Point) (hφ : Function.Injective φ) :
    affineMarkingType (L := L) (N := N) W b :=
  let E := extensionModel (L := L) W b
  let e := (W.baseChange L).toEllipticCurveGeomPointsMulEquiv
  (ModuliProblem.gammaEquiv E).symm ⟨e.symm.toMonoidHom.comp φ.toMultiplicative,
    (E.curve.isDrinfeldBasis_iff_injective hN).mpr (e.symm.injective.comp hφ)⟩

/-- The actual Drinfeld marking constructed from an affine marking has the supplied affine
coordinates at every vector of the standard level module. -/
theorem affineMarking_value (b : Spec (.of F) ⟶ Spec (.of K)) (hN : (N : L) ≠ 0)
    (φ : ZMod N × ZMod N →+ (W.baseChange L).toAffine.Point) (hφ : Function.Injective φ)
    (v : ZMod N × ZMod N) :
    let E := extensionModel (L := L) W b
    let e := (W.baseChange L).toEllipticCurveGeomPointsMulEquiv
    (e ((ModuliProblem.gammaEquiv E (affineMarking W b hN φ hφ)).val
      (Multiplicative.ofAdd v))).toAdd = φ v := by
  dsimp only
  unfold affineMarking
  rw [Equiv.apply_symm_apply]
  change ((W.baseChange L).toEllipticCurveGeomPointsMulEquiv
    ((W.baseChange L).toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd (φ v)))).toAdd =
      φ v
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- On the classifying morphism, a coefficient automorphism inducing a basis change
agrees with that basis change on the full-level scheme. -/
theorem classifyFullLevel_comp_schemeIso_of_marking_transport
    (b : Spec (.of F) ⟶ Spec (.of K)) (σ : L →ₐ[F] L)
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (g : GL (Fin 2) (ZMod N))
    (α : affineMarkingType (L := L) (N := N) W b)
    (h : (ModuliProblem.gamma (Spec (.of K)) N).map (extensionAut W b σ).op α =
      changeMark g α) :
    classifyFullLevel α ≫ (schemeIso hN hlevel g).hom = autBase σ ≫ classifyFullLevel α := by
  rw [← classify_changeMark hN hlevel g α, ← h]
  exact classifyFullLevel_map (extensionAut W b σ) α

/-- If a coefficient map acts on a marking as a change of basis, that change of
basis fixes its actual scheme-theoretic classifying point. -/
theorem classifyingPoint_fixed_of_marking_transport
    (b : Spec (.of F) ⟶ Spec (.of K)) (σ : L →ₐ[F] L)
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (g : GL (Fin 2) (ZMod N))
    (α : affineMarkingType (L := L) (N := N) W b)
    (h : (ModuliProblem.gamma (Spec (.of K)) N).map (extensionAut W b σ).op α =
      changeMark g α) :
    let x := classifyFullLevel (X := extensionModel W b) α (closedPoint L)
    (schemeIso hN hlevel g).hom x = x := by
  dsimp only
  have he := classifyFullLevel_comp_schemeIso_of_marking_transport W b σ hN hlevel g α h
  have hx := congrArg (fun m : Spec (.of L) ⟶ fullLevelScheme K N ↦ m (closedPoint L)) he
  change (schemeIso hN hlevel g).hom
      ((classifyFullLevel (X := extensionModel W b) α) (closedPoint L)) =
    (classifyFullLevel (X := extensionModel W b) α) ((autBase σ) (closedPoint L)) at hx
  rw [Subsingleton.elim ((autBase σ) (closedPoint L)) (closedPoint L)] at hx
  exact hx

/-- The standard upper unipotent acts on column vectors by (a,b) ↦ (a+r*b,b). -/
def upperUnipotent (r : ZMod N) : GL (Fin 2) (ZMod N) :=
  Matrix.SpecialLinearGroup.toGL
    (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide) r)

omit [NeZero N] in
theorem upperUnipotent_apply (r a b : ZMod N) :
    zmodProdMulAutEquiv N (upperUnipotent r) (Multiplicative.ofAdd (a, b)) =
      Multiplicative.ofAdd (a + r * b, b) := by
  rw [zmodProdMulAutEquiv_apply]
  change Multiplicative.ofAdd
    (((Matrix.transvection 0 1 r : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0) * a +
      ((Matrix.transvection 0 1 r : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 1) * b,
    ((Matrix.transvection 0 1 r : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0) * a +
      ((Matrix.transvection 0 1 r : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 1) * b) = _
  simp [Matrix.transvection, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide]

/-- Compatibility of an affine marking with a coefficient map and a transvection
gives the corresponding equality of actual full-level markings. -/
theorem affineMarking_transport_upper
    (b : Spec (.of F) ⟶ Spec (.of K)) (σ : L →ₐ[F] L)
    (hN : (N : L) ≠ 0) (φ : ZMod N × ZMod N →+ (W.baseChange L).toAffine.Point)
    (hφ : Function.Injective φ) (r : ZMod N)
    (h : ∀ a c, Point.map σ (φ (a,c)) = φ (a+r*c,c)) :
    (ModuliProblem.gamma (Spec (.of K)) N).map (extensionAut W b σ).op
      (affineMarking W b hN φ hφ) =
    changeMark (upperUnipotent r) (affineMarking W b hN φ hφ) := by
  let E := extensionModel (L := L) W b
  let α := affineMarking W b hN φ hφ
  let e := (W.baseChange L).toEllipticCurveGeomPointsMulEquiv
  apply (ModuliProblem.gammaEquiv E).injective
  apply Subtype.ext
  apply MonoidHom.ext
  intro a
  obtain ⟨⟨a,c⟩, rfl⟩ := Multiplicative.ofAdd.surjective a
  change (ModuliProblem.gammaEquiv E
    ((ModuliProblem.gamma (Spec (.of K)) N).map (extensionAut W b σ).op α)).val
      (Multiplicative.ofAdd (a,c)) =
    (ModuliProblem.gammaEquiv E (changeMark (upperUnipotent r) α)).val
      (Multiplicative.ofAdd (a,c))
  rw [ModuliProblem.gammaEquiv_map, changeMark, ModuliProblem.gammaEquiv_gammaAction_hom_app]
  simp only [MonoidHom.comp_apply, MulOpposite.unop_op]
  have hα : (ModuliProblem.gammaEquiv E α).val =
      e.symm.toMonoidHom.comp φ.toMultiplicative := by
    unfold α affineMarking
    rw [Equiv.apply_symm_apply]
  rw [hα]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, upperUnipotent_apply]
  change EllipticCurveGeom.pointsPullback (extensionAut W b σ).isPullback
    (extensionAut W b σ).zero_total (e.symm (Multiplicative.ofAdd (φ (a,c)))) =
    e.symm (Multiplicative.ofAdd (φ (a+r*c,c)))
  exact (pointsPullback_extensionAut W b σ (φ (a,c))).trans (congrArg (e.symm ∘ Multiplicative.ofAdd)
    (h a c))

#print axioms affineMarking_transport_upper
#print axioms pointsPullback_extensionAut
#print axioms classifyingPoint_fixed_of_marking_transport

end

end IgusaTameCuspInertia
