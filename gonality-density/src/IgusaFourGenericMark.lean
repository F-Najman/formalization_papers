import IgusaFourParameterRecovery
import IgusaFourDivision
import IgusaLevelFourComponent

/-! # The generic level-four marked point has full field of definition -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaFullLevelUniversal IgusaPrincipalMass
namespace IgusaLevelFour
noncomputable section

variable {K L : Type} [Field K] [Field L] (h4 : (4 : K) ≠ 0)

abbrev universalJ : Γ(fullLevelScheme K 4,⊤) := (universalFamily K 4 h4 (by decide)).curve.j

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A point of the fine modular scheme over any extension field has a Weierstrass
model over that field with its full marking. Thus its j-value has a rational
Legendre parameter whose value and complement are squares there. -/
theorem legendre_value_spec (h2 : (2 : L) ≠ 0) (u : Spec (.of L) ⟶ fullLevelScheme K 4) :
    ∃ l : L, l ≠ 0 ∧ IsSquare l ∧ IsSquare (1-l) ∧
      (Scheme.ΓSpecIso (.of L)).hom (u.appTop (universalJ h4)) = legendreJValue l := by
  let U := universalFamily K 4 h4 (by decide)
  let E := U.baseChangeFunctor.obj (Over.mk u)
  let i : E ⟶ U := U.baseChangeFunctorHom (Over.mk u)
  obtain ⟨W,hW,e,he,hz⟩ := E.curve.exists_iso_toEllipticCurveGeom
  let V := EllObj.mk (Spec (.of L)) E.structureMap W.toEllipticCurveGeom
  have hp : IsPullback e.hom W.toEllipticCurveGeom.structureMap E.curve.structureMap (𝟙 (Spec (.of L))) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  let a : V ⟶ E := {
    base := 𝟙 _, base_structureMap := Category.id_comp _
    total := e.hom, isPullback := hp
    zero_total := hz.trans (Category.id_comp _).symm }
  let g := a ≫ i
  let β := (ModuliProblem.gamma (Spec (.of K)) 4).map g.op (universalMark K 4 h4 (by decide))
  obtain ⟨l,hl,_,h₁,h₂,hj⟩ := IgusaFourDivision.exists_parameter_squares_j_of_fullLevel h2 E.structureMap β
  refine ⟨l,hl,h₁,h₂,?_⟩
  have hb : g.base = u := Category.id_comp u
  have H : g.base.appTop (universalJ h4) = W.toEllipticCurveGeom.j :=
    EllipticCurveGeom.appTop_j_of_isPullback g.isPullback g.zero_total
  rw [hb,WeierstrassCurve.j_toEllipticCurveGeom] at H
  exact (congrArg (fun x => (Scheme.ΓSpecIso (.of L)).hom x) H).trans
    (((Scheme.ΓSpecIso (.of L)).inv_hom_id_apply W.j).trans hj)

variable (K) [IsAlgClosed K] [NeZero (2 : K)]

theorem generic_section_value (h4 : (4 : K) ≠ 0) :
    (Scheme.ΓSpecIso (.of (RatFunc K))).hom ((conicClassifyingMap K).appTop (universalJ h4)) = genericJ K := by
  let V := EllObj.mk (Spec (.of (RatFunc K))) (Spec.map (CommRingCat.ofHom (algebraMap K (RatFunc K))))
    (scaledLegendre 1 (conicParameter K)).toEllipticCurveGeom
  obtain ⟨g,⟨hg,_⟩,_⟩ := existsUnique_universalFamily K 4 h4 (by decide) (X := V) (conic_fullLevel K).some
  have h : g.base.appTop (universalJ h4) = (scaledLegendre 1 (conicParameter K)).toEllipticCurveGeom.j :=
    EllipticCurveGeom.appTop_j_of_isPullback g.isPullback g.zero_total
  have he : g.base = conicClassifyingMap K := hg
  rw [he,WeierstrassCurve.j_toEllipticCurveGeom] at h
  exact (congrArg (fun x => (Scheme.ΓSpecIso (.of (RatFunc K))).hom x) h).trans
    ((Scheme.ΓSpecIso (.of (RatFunc K))).inv_hom_id_apply _)

/-- No proper intermediate field of K(t)/K can carry a point with this j-value:
the reconstructed Legendre parameter forces the generic degree 24. -/
theorem generic_field_of_definition (h4 : (4 : K) ≠ 0) (J : IntermediateField K (RatFunc K))
    (u : Spec (.of J) ⟶ fullLevelScheme K 4)
    (hu : Spec.map (CommRingCat.ofHom J.val.toRingHom) ≫ u = conicClassifyingMap K) : J = ⊤ := by
  have h2 : (2 : J) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap K J)).mpr (NeZero.ne (2 : K))
  obtain ⟨l,hl,ha,hb,hj⟩ := legendre_value_spec h4 h2 u
  apply field_eq_top_of_legendre K J l hl ha hb
  rw [← hj, ← generic_section_value K h4, ← hu]
  exact (congrArg (fun f : Γ(Spec (.of J),⊤) ⟶ CommRingCat.of (RatFunc K) => f (u.appTop (universalJ h4)))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom J.val.toRingHom))).symm

end
end IgusaLevelFour
