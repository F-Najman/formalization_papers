import IgusaTameCuspFunctionField
import IgusaTameGenusGenericRatio

/-! # The marked ratio on the function field of a tame component -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve WeierstrassCurve.Affine IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaTameCuspInertia IgusaTameGenus IgusaMarkedTower

namespace IgusaPrimeRatio

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u

attribute [local instance] Classical.decEq

section Coefficients

variable {K F L : Type u} [Field K] [Field F] [Field L] [Algebra F L]
variable (W : WeierstrassCurve F) [W.IsElliptic]
variable (b : Spec (.of F) ⟶ Spec (.of K))

private def extensionToModel :
    extensionModel (L := L) W b ⟶ fieldModel W b :=
  { base := extBase
    base_structureMap := rfl
    total := (W.baseChange L).toEllipticCurveGeomIso.hom ≫
      W.projModelBaseChange (algebraMap F L) ≫ W.toEllipticCurveGeomIso.inv
    isPullback := W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap F L)
    zero_total := W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap F L) }

private theorem projectivePoint_mapAlong (P : W.toAffine.Point) :
    let f := algebraMap F L
    ((W.baseChange L).projModelPointsEquiv.symm (Point.mapAlong f f.injective P)).val ≫
      W.projModelBaseChange f =
    extBase ≫ (W.projModelPointsEquiv.symm P).val := by
  let f := algebraMap F L
  cases P with
  | zero =>
    change ((W.baseChange L).projModelPointsEquiv.symm 0).val ≫ W.projModelBaseChange f =
      extBase ≫ (W.projModelPointsEquiv.symm 0).val
    rw [congrArg Subtype.val ((W.baseChange L).projModelPointsEquiv.symm_apply_eq.mpr
      (W.baseChange L).projModelPointsEquiv_projModelZero.symm),
      congrArg Subtype.val (W.projModelPointsEquiv.symm_apply_eq.mpr
        W.projModelPointsEquiv_projModelZero.symm)]
    exact W.projModelZero_projModelBaseChange f
  | some x y h =>
    let h' : (W.map f).toAffine.Nonsingular (f x) (f y) :=
      (Affine.map_nonsingular W.toAffine f.injective x y).mpr h
    let hE : (W.toProjective.map (RingHom.id F)).Equation ![x, y, 1] :=
      (Projective.equation_some _ _).mpr h.1
    let hu : IsUnit (![x, y, 1] (2 : Fin 3)) := by simp
    let q : {p : Spec (.of F) ⟶ W.projModel // p ≫ W.projModelOver = 𝟙 _} :=
      ⟨W.projModelPoint (RingHom.id F) hE hu, by simp⟩
    have hq : W.projModelPointsEquiv q = .some x y h :=
      (projModelPointsEquiv_projModelPoint W hE hu).trans
        (Projective.Point.toAffine_some ((Projective.nonsingular_some _ _).mpr h))
    change ((W.map f).projModelPointsEquiv.symm (.some (f x) (f y) h')).val ≫
      W.projModelBaseChange f = Spec.map (CommRingCat.ofHom f) ≫
        (W.projModelPointsEquiv.symm (.some x y h)).val
    rw [W.projModelPointsEquiv_symm_some_projModelBaseChange f h',
      congrArg Subtype.val (W.projModelPointsEquiv.symm_apply_eq.mpr hq.symm)]
    change _ = Spec.map (CommRingCat.ofHom f) ≫ W.projModelPoint (RingHom.id F) hE hu
    rw [SpecMap_projModelPoint]
    apply (projModelPoint_eq_projModelPoint_iff_of_apply_eq (by simp)).mpr
    refine ⟨(RingHom.comp_id f).symm, ?_⟩
    ext i
    fin_cases i <;> simp

private theorem pointsPullback_extension (P : W.toAffine.Point) :
    let f := extensionToModel (L := L) W b
    let e := (W.baseChange L).toEllipticCurveGeomPointsMulEquiv
    EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
      (W.toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd P)) =
        e.symm (Multiplicative.ofAdd
          (Point.mapAlong (algebraMap F L) (algebraMap F L).injective P)) := by
  dsimp only
  symm
  apply (EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr
  rw [toEllipticCurveGeomPointsMulEquiv_symm_apply_left,
    toEllipticCurveGeomPointsMulEquiv_symm_apply_left]
  simp only [extensionToModel, Category.assoc, Iso.inv_hom_id_assoc, toAdd_ofAdd]
  rw [← Category.assoc _ (W.projModelBaseChange _), projectivePoint_mapAlong,
    Category.assoc]

variable {N : ℕ} [NeZero N]

private abbrev Basis (V : WeierstrassCurve F) [V.IsElliptic]
    (c : Spec (.of F) ⟶ Spec (.of K)) :=
  (ModuliProblem.gamma (Spec (.of K)) N).obj (op (fieldModel V c))

private theorem basisPoint_map_extension (α : Basis (N := N) W b) (v : ZMod N × ZMod N) :
    basisPoint ((ModuliProblem.gamma (Spec (.of K)) N).map
      (extensionToModel (L := L) W b).op α) v =
    Point.mapAlong (algebraMap F L) (algebraMap F L).injective (basisPoint α v) := by
  unfold basisPoint
  rw [ModuliProblem.gammaEquiv_map, MonoidHom.comp_apply]
  let P := (ModuliProblem.gammaEquiv (fieldModel W b) α).val (Multiplicative.ofAdd v)
  have h := pointsPullback_extension (L := L) W b (W.toEllipticCurveGeomPointsMulEquiv P).toAdd
  have he : W.toEllipticCurveGeomPointsMulEquiv.symm
      (Multiplicative.ofAdd (W.toEllipticCurveGeomPointsMulEquiv P).toAdd) = P :=
    W.toEllipticCurveGeomPointsMulEquiv.symm_apply_apply P
  rw [he] at h
  change ((W.baseChange L).toEllipticCurveGeomPointsMulEquiv
    (EllipticCurveGeom.pointsPullback (extensionToModel (L := L) W b).isPullback
      (extensionToModel (L := L) W b).zero_total P)).toAdd = _
  rw [h, MulEquiv.apply_symm_apply]
  rfl

/-- A marked ratio pulled through a field map can be evaluated on any equation and marking
that classify the resulting field-valued moduli point. -/
theorem mapped_ratio_eq_of_classify (hN : (N : K) ≠ 0) (hL : (N : L) ≠ 0)
    (hlevel : 4 ≤ N) (α : Basis (N := N) W b)
    {V : WeierstrassCurve L} [V.IsElliptic] {c : Spec (.of L) ⟶ Spec (.of K)}
    (β : Basis (N := N) V c)
    (hb : extBase ≫ b = c)
    (hc : extBase ≫ classifyFullLevel α = classifyFullLevel β) :
    algebraMap F L (markedXRatio (basisPoint α (1, 0)) (basisPoint α (0, 1))) =
      markedXRatio (basisPoint β (1, 0)) (basisPoint β (0, 1)) := by
  subst c
  let α' := (ModuliProblem.gamma (Spec (.of K)) N).map (extensionToModel (L := L) W b).op α
  have hα : classifyFullLevel α' = classifyFullLevel β :=
    (classifyFullLevel_map (extensionToModel (L := L) W b) α).trans hc
  have h := markedXRatio_eq_of_classify hN hL hlevel α' β hα
  rw [show basisPoint α' (1, 0) = _ from basisPoint_map_extension W b α (1, 0),
    show basisPoint α' (0, 1) = _ from basisPoint_map_extension W b α (0, 1),
    markedXRatio_mapAlong] at h
  exact h

end Coefficients

section Generic

variable {K : Type u} [Field K] {N p : ℕ} [NeZero N] (T : Mark K p N)

/-- The generic point of the marked tame component as a point of the fine modular scheme. -/
abbrev genericPointMap : Spec T.base.functionField ⟶ fullLevelScheme K N :=
  T.base.fromSpecStalk (genericPoint T.base) ≫ T.inclusion

abbrev genericBaseMap : Spec T.base.functionField ⟶ Spec (.of K) :=
  genericPointMap T ≫ (fullLevelSchemeOver K N T.tame T.fine).hom

private structure GenericEquation where
  equation : WeierstrassCurve T.base.functionField
  elliptic : equation.IsElliptic
  marking : letI := elliptic
    Basis (N := N) equation (genericBaseMap T)
  classifies : letI := elliptic
    classifyFullLevel marking = genericPointMap T

private def genericEquation : GenericEquation T := Classical.choice (by
  obtain ⟨W, hW, α, hα⟩ := exists_equation_at_fullLevel T.tame T.fine (genericPointMap T)
  exact ⟨⟨W, hW, α, hα⟩⟩)

/-- The rational function given by the marked x-coordinate ratio on the actual component. -/
def ratio : T.base.functionField :=
  let D := genericEquation T
  letI := D.elliptic
  markedXRatio (basisPoint D.marking (1, 0)) (basisPoint D.marking (0, 1))

/-- The generic marked ratio evaluates on every field-valued point factoring through the
generic point, using the equation and the marking of that point. -/
theorem ratio_apply (hlevel : 4 ≤ N) {L : Type u} [Field L]
    (φ : T.base.functionField →+* L)
    {V : WeierstrassCurve L} [V.IsElliptic] {c : Spec (.of L) ⟶ Spec (.of K)}
    (β : Basis (N := N) V c) (hL : (N : L) ≠ 0)
    (hb : Spec.map (CommRingCat.ofHom φ) ≫ genericBaseMap T = c)
    (hc : Spec.map (CommRingCat.ofHom φ) ≫ genericPointMap T = classifyFullLevel β) :
    φ (ratio T) = markedXRatio (basisPoint β (1, 0)) (basisPoint β (0, 1)) := by
  let D := genericEquation T
  let := D.elliptic
  let : Algebra T.base.functionField L := φ.toAlgebra
  have hD : extBase ≫ classifyFullLevel D.marking = classifyFullLevel β := by
    rw [D.classifies]
    exact hc
  exact mapped_ratio_eq_of_classify D.equation (genericBaseMap T) T.tame hL
    hlevel D.marking β hb hD

/-- The generic component ratio has an equation with the component j-invariant and
the specified torsion points of the generic marking. -/
theorem exists_ratio_equation {k : Type} [Field k] (M : Mark k p N) :
    ∃ (W : WeierstrassCurve M.base.functionField) (hW : W.IsElliptic),
      letI := hW
      ∃ (P Q : W.toAffine.Point),
        W.j = IgusaModularDegree.tameJ M ∧ addOrderOf P = N ∧
        Q ≠ 0 ∧ N • Q = 0 ∧ ratio M = markedXRatio P Q := by
  let D := genericEquation M
  let : D.equation.IsElliptic := D.elliptic
  let U := universalFamily k N M.tame M.fine
  obtain ⟨f, ⟨hf, -⟩, _⟩ := existsUnique_universalFamily k N M.tame M.fine D.marking
  let i := U.baseChangeFunctorHom (Over.mk M.inclusion)
  have hVi : M.inclusion.appTop U.curve.j = (IgusaAuxiliaryOrdinary.markedFamily M).curve.j :=
    EllipticCurveGeom.appTop_j_of_isPullback i.isPullback i.zero_total
  have hb : f.base = genericPointMap M := hf.trans D.classifies
  have hbJ : f.base.appTop U.curve.j = D.equation.toEllipticCurveGeom.j :=
    EllipticCurveGeom.appTop_j_of_isPullback f.isPullback f.zero_total
  rw [hb, WeierstrassCurve.j_toEllipticCurveGeom] at hbJ
  let L := M.base.functionField
  let q := M.base.fromSpecStalk (genericPoint M.base)
  let j := (IgusaAuxiliaryOrdinary.markedFamily M).curve.j
  have hx : q.appTop j = (Scheme.ΓSpecIso L).inv D.equation.j := by
    change q.appTop (M.inclusion.appTop U.curve.j) = _ at hbJ
    rwa [hVi] at hbJ
  have heval : (Scheme.ΓSpecIso L).hom (q.appTop j) = IgusaModularDegree.tameJ M := by
    unfold q IgusaModularDegree.tameJ
    rw [Scheme.fromSpecStalk_appTop]
    simp only [CommRingCat.comp_apply]
    let r : op (⊤ : (Spec L).Opens) ⟶ op (⊤ : (Spec L).Opens) := (homOfLE le_top).op
    have hr : r = 𝟙 _ := Subsingleton.elim _ _
    change (Scheme.ΓSpecIso L).hom (((Spec L).presheaf.map r)
      ((Scheme.ΓSpecIso L).inv (M.base.germToFunctionField ⊤ j))) = _
    rw [hr, (Spec L).presheaf.map_id, CommRingCat.id_apply, Iso.inv_hom_id_apply]
  have hJ : D.equation.j = IgusaModularDegree.tameJ M := by
    rwa [hx, Iso.inv_hom_id_apply] at heval
  let A : ZMod N × ZMod N →+ D.equation.toAffine.Point :=
    AddMonoidHom.mk' (basisPoint D.marking) (basisPoint_add D.marking)
  have hN : (N : L) ≠ 0 := by
    exact (map_natCast (algebraMap k L) N).symm ▸
      (_root_.map_ne_zero (algebraMap k L)).mpr M.tame
  have hi : Function.Injective A := basisPoint_injective hN D.marking
  let inl := AddMonoidHom.inl (ZMod N) (ZMod N)
  have hinl : Function.Injective inl := fun _ _ h => congrArg Prod.fst h
  have hN' : 1 < N := by have := M.fine; omega
  let : Fact (1 < N) := ⟨hN'⟩
  have hP : addOrderOf (A (1, 0)) = N :=
    (addOrderOf_injective (A.comp inl) (hi.comp hinl) 1).trans (ZMod.addOrderOf_one N)
  have hQ : A (0, 1) ≠ 0 := by
    intro hz
    rw [← map_zero A] at hz
    have h := congrArg Prod.snd (hi hz)
    exact one_ne_zero h
  have hNQ : N • A (0, 1) = 0 := by
    rw [← map_nsmul, ← map_zero A]
    congr 1
    ext <;> simp [nsmul_eq_mul]
  exact ⟨D.equation, D.elliptic, A (1, 0), A (0, 1), hJ, hP, hQ, hNQ, rfl⟩

/-- The generic ratio is nonzero at every level at least four. -/
theorem ratio_ne_zero (hlevel : 4 ≤ N) : ratio T ≠ 0 := by
  let D := genericEquation T
  let : D.equation.IsElliptic := D.elliptic
  let A : ZMod N × ZMod N →+ D.equation.toAffine.Point :=
    AddMonoidHom.mk' (basisPoint D.marking) (basisPoint_add D.marking)
  have hN : (N : T.base.functionField) ≠ 0 := by
    exact (map_natCast (algebraMap K T.base.functionField) N).symm ▸
      (_root_.map_ne_zero (algebraMap K T.base.functionField)).mpr T.tame
  have hi : Function.Injective A := basisPoint_injective hN D.marking
  let : Fact (1 < N) := ⟨by omega⟩
  have small : ∀ i : ℕ, 0 < i → i < N → (i : ZMod N) ≠ 0 := by
    intro i hi₀ hiN h
    exact hiN.not_ge (Nat.le_of_dvd hi₀ ((ZMod.natCast_eq_zero_iff i N).mp h))
  have h₂ : ((1, 0) : ZMod N × ZMod N) + (1, 0) ≠ 0 := by
    intro h
    exact small 2 (by decide) (by omega) (by simpa [one_add_one_eq_two] using congrArg Prod.fst h)
  have h₃ : ((1, 0) : ZMod N × ZMod N) + (1, 0) + (1, 0) ≠ 0 := by
    intro h
    have H := congrArg Prod.fst h
    change (1 : ZMod N) + 1 + 1 = 0 at H
    have H' : (1 : ZMod N) + 1 + 1 = ((3 : ℕ) : ZMod N) := by norm_num
    exact small 3 (by decide) (by omega) (H'.symm.trans H)
  change markedXRatio (A (1, 0)) (A (0, 1)) ≠ 0
  apply markedXRatio_ne_zero
  · exact (map_ne_zero_iff A hi).mpr (by simp)
  · rw [← A.map_add]
    exact (map_ne_zero_iff A hi).mpr h₂
  · rw [← A.map_add, ← A.map_add]
    exact (map_ne_zero_iff A hi).mpr h₃
  · exact hi.ne (by simp)
  · rw [← A.map_neg]
    exact hi.ne (by simp)

end Generic

#print axioms ratio_apply
#print axioms exists_ratio_equation
#print axioms ratio_ne_zero

end

end IgusaPrimeRatio
