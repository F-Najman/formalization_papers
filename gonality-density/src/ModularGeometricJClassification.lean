import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass

/-!
# Geometric j-classification of elliptic schemes
-/

open AlgebraicGeometry CategoryTheory Limits WeierstrassCurve
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom

namespace NajmanSupersingular.YOneModel

universe u

variable {F : Type u} [Field F]

private theorem j_of_weierstrass_chart {E : EllipticCurveGeom (Spec (.of F))}
    (W : WeierstrassCurve F) [W.IsElliptic]
    (e : W.toEllipticCurveGeom.carrier ≅ E.carrier)
    (ho : e.hom ≫ E.structureMap = W.toEllipticCurveGeom.structureMap)
    (hz : W.toEllipticCurveGeom.zero ≫ e.hom = E.zero) :
    (Scheme.ΓSpecIso (.of F)).hom E.j = W.j := by
  have hp : IsPullback e.hom W.toEllipticCurveGeom.structureMap E.structureMap (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using ho⟩
  have hj := appTop_j_of_isPullback hp (by simpa using hz)
  rw [Scheme.Hom.id_appTop, CommRingCat.id_apply, W.j_toEllipticCurveGeom] at hj
  exact (congrArg (Scheme.ΓSpecIso (.of F)).hom hj).trans (by simp)

/-- Equal j-invariants over an algebraically closed field give a pointed isomorphism
of elliptic schemes, including at the exceptional j-values. -/
theorem exists_pointedEllipticIso_of_j_eq_algClosed [IsAlgClosed F]
    (E E' : EllipticCurveGeom (Spec (.of F))) (hj : E.j = E'.j) :
    ∃ e : E'.carrier ≅ E.carrier,
      e.hom ≫ E.structureMap = E'.structureMap ∧ E'.zero ≫ e.hom = E.zero := by
  obtain ⟨W, hW, eW, eWo, eWz⟩ := E.exists_iso_toEllipticCurveGeom
  obtain ⟨V, hV, eV, eVo, eVz⟩ := E'.exists_iso_toEllipticCurveGeom
  have ew := j_of_weierstrass_chart W eW eWo eWz
  have ev := j_of_weierstrass_chart V eV eVo eVz
  have heq : W.j = V.j := ew.symm.trans ((congrArg (Scheme.ΓSpecIso (.of F)).hom hj).trans ev)
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq W V heq
  let q : V.projModel ≅ W.projModel := (eqToIso (congrArg projModel hC.symm)) ≪≫
    W.projModelVariableChangeIso C
  have qo : q.hom ≫ W.projModelOver = V.projModelOver := by
    dsimp [q]
    rw [Category.assoc, projModelVariableChangeIso_hom_projModelOver]
    cases hC
    simp
  have qz : V.projModelZero ≫ q.hom = W.projModelZero := by
    dsimp [q]
    rw [← Category.assoc]
    have h : V.projModelZero ≫ eqToHom (congrArg projModel hC.symm) = (C • W).projModelZero := by
      cases hC
      simp
    rw [h, projModelZero_projModelVariableChangeIso_hom]
  let x := W.toEllipticCurveGeomIso
  let y := V.toEllipticCurveGeomIso
  have inv_over {X Y S : Scheme.{u}} (e : X ≅ Y)
      {f : X ⟶ S} {g : Y ⟶ S} (h : e.hom ≫ g = f) : e.inv ≫ f = g :=
    (Iso.inv_comp_eq e).2 h.symm
  have zero_inv {X Y S : Scheme.{u}} (e : X ≅ Y)
      {a : S ⟶ X} {b : S ⟶ Y} (h : a ≫ e.hom = b) : b ≫ e.inv = a :=
    (Iso.comp_inv_eq e).2 h.symm
  refine ⟨eV.symm ≪≫ y ≪≫ q ≪≫ x.symm ≪≫ eW, ?_, ?_⟩
  · change (eV.inv ≫ y.hom ≫ q.hom ≫ x.inv ≫ eW.hom) ≫ E.structureMap = E'.structureMap
    have hy : y.hom ≫ V.projModelOver = V.toEllipticCurveGeom.structureMap :=
      V.toEllipticCurveGeomIso_hom_projModelOver
    simp only [Category.assoc, eWo, inv_over x W.toEllipticCurveGeomIso_hom_projModelOver,
      qo, hy, inv_over eV eVo]
  · change E'.zero ≫ eV.inv ≫ y.hom ≫ q.hom ≫ x.inv ≫ eW.hom = E.zero
    rw [reassoc_of% zero_inv eV eVz, V.zero_toEllipticCurveGeomIso_hom_assoc,
      reassoc_of% qz, reassoc_of% zero_inv x W.zero_toEllipticCurveGeomIso_hom, eWz]

#print axioms exists_pointedEllipticIso_of_j_eq_algClosed

end NajmanSupersingular.YOneModel
