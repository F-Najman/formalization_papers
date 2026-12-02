import IgusaLevelFourComponent
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # A marked Weierstrass model on every full level-four component -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrincipalMass IgusaFullLevelUniversal

namespace IgusaLevelFour
noncomputable section

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]

omit [IsAlgClosed K] in
private theorem four_ne_zero : (4 : K) ≠ 0 := by
  simpa only [show (2 : K)^2 = 4 by norm_num] using pow_ne_zero 2 (NeZero.ne (2 : K))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Each component contains a closed point represented by an elliptic Weierstrass
equation over the algebraically closed ground field with an actual full marking. -/
theorem exists_closedModel_mark_on (x : fullLevelScheme K 4) :
    ∃ (W : WeierstrassCurve K) (hW : W.IsElliptic),
      letI := hW
      ∃ β : (ModuliProblem.gamma (Spec (.of K)) 4).obj
        (op (EllObj.mk (Spec (.of K)) (𝟙 _) W.toEllipticCurveGeom)),
        classifyFullLevel β (closedPoint K) ∈ connectedComponent x := by
  let h4 := four_ne_zero K
  let Y := fullLevelScheme K 4
  let m : Y ⟶ Spec (.of K) := (fullLevelSchemeOver K 4 h4 (by decide)).hom
  have sm : SmoothOfRelativeDimension 1 m := fullLevelScheme_smooth K 4 h4 (by decide)
  have : LocallyOfFiniteType m := inferInstance
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace m
  let O := componentOpen K 4 h4 (by decide) x
  have hx : x ∈ O := mem_connectedComponent
  obtain ⟨y, hyO, hyC⟩ := nonempty_inter_closedPoints (Z := (O : Set Y))
    ⟨x, hx⟩ O.isOpen.isLocallyClosed
  let s := pointOfClosedPoint m y hyC
  let U := universalFamily K 4 h4 (by decide)
  let T := Over.mk s
  let E := U.baseChangeFunctor.obj T
  have hs : s ≫ U.structureMap = 𝟙 _ := by
    change s ≫ (universalFamily K 4 h4 (by decide)).structureMap = 𝟙 _
    rw [universalFamily_structureMap]
    exact pointOfClosedPoint_comp m y hyC
  obtain ⟨W, hW, e, he, hz⟩ := E.curve.exists_iso_toEllipticCurveGeom
  let V := EllObj.mk (Spec (.of K)) (𝟙 _) W.toEllipticCurveGeom
  have hp : IsPullback e.hom W.toEllipticCurveGeom.structureMap E.curve.structureMap (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  let a : V ⟶ E :=
    { base := 𝟙 _
      base_structureMap := by
        change 𝟙 (Spec (.of K)) ≫ (s ≫ U.structureMap) = 𝟙 (Spec (.of K))
        exact (Category.id_comp _).trans hs
      total := e.hom
      isPullback := hp
      zero_total := hz.trans (Category.id_comp _).symm }
  let g : V ⟶ U := a ≫ U.baseChangeFunctorHom T
  let β := (ModuliProblem.gamma (Spec (.of K)) 4).map g.op (universalMark K 4 h4 (by decide))
  refine ⟨W, hW, β, ?_⟩
  have hg : g.base = s := Category.id_comp _
  have hβ : classifyFullLevel β = s := by
    change classifyFullLevel ((ModuliProblem.gamma (Spec (.of K)) 4).map g.op
      (universalMark K 4 h4 (by decide))) = s
    rw [classifyFullLevel_map, classify_universalMark]
    change (g.base : Spec (.of K) ⟶ Y) ≫ 𝟙 Y = s
    exact (Category.comp_id _).trans hg
  rw [hβ, pointOfClosedPoint_apply]
  exact hyO

#print axioms exists_closedModel_mark_on

end
end IgusaLevelFour
