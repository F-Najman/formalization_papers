import IgusaModularJDegree
import IgusaFourComponentIso
import IgusaFourMarkOrbit

/-! # The j-degree on every marked component of tame level four -/

open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry Polynomial
open IgusaGonality IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaAuxiliaryOrdinary IgusaTameAction
open scoped MatrixGroups IntermediateField

namespace IgusaLevelFour
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (T : Mark K p 4)

private local instance conic_scalarTower :
    IsScalarTower K (ConicOpenRing K) (RatFunc K) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K K[X] (ConicOpenRing K),
      IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
      IsScalarTower.algebraMap_apply K[X] (ConicOpenRing K) (RatFunc K)]

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem eq_eval_global_section [NeZero (2 : K)]
    (f : Spec (.of (ConicOpenRing K)) ⟶ T.base) [IsOpenImmersion f]
    (hf : f ≫ (T.base ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K (ConicOpenRing K))))
    (z : Γ(T.base, ⊤)) :
    f.functionFieldAlgEquivOfIsOpenImmersion hf (RatFunc K) (T.base.germToFunctionField ⊤ z) =
      conicOpenToRatFunc K ((Scheme.ΓSpecIso (.of (ConicOpenRing K))).hom (f.appTop z)) := by
  let V := f ''ᵁ (⊤ : (Spec (.of (ConicOpenRing K))).Opens)
  let x : Spec (.of (ConicOpenRing K)) := Classical.arbitrary _
  let : Nonempty (f ''ᵁ (⊤ : (Spec (.of (ConicOpenRing K))).Opens)) := ⟨⟨f x, ⟨x, trivial, rfl⟩⟩⟩
  let q : V ⟶ ⊤ := homOfLE le_top
  have hres : T.base.presheaf.map q.op ≫ T.base.germToFunctionField V =
      T.base.germToFunctionField ⊤ :=
    T.base.presheaf.germ_res q (genericPoint T.base) _
  have happ : T.base.presheaf.map q.op ≫ (f.appIso ⊤).hom = f.appTop := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    simp only [Scheme.Hom.preimage_top]
  rw [← hres, CommRingCat.comp_apply, Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion_germToFunctionField]
  change conicOpenToRatFunc K ((Scheme.ΓSpecIso (.of (ConicOpenRing K))).hom
    ((f.appIso ⊤).hom (T.base.presheaf.map q.op z))) = _
  rw [← CommRingCat.comp_apply (T.base.presheaf.map q.op) (f.appIso ⊤).hom, happ]

/-- Every marked tame level-four component is parametrized by the conic chart,
with the actual universal j-function given by the generic Legendre j-expression. -/
theorem exists_equiv_send_tameJ [NeZero (2 : K)] :
    ∃ (e : T.base.functionField ≃ₐ[K] RatFunc K),
      e (IgusaModularDegree.tameJ T) = (scaledLegendre 1 (conicParameter K)).j := by
  obtain ⟨S, g, hS, hg⟩ := exists_conicMark_orbit K T
  let a := schemeIso T.tame T.fine g
  let C := conicOpenClassifyingMap K
  let : IsOpenImmersion C := conicOpenClassifyingMap_isOpenImmersion K
  have hC : Set.range C = connectedComponent S.point :=
    (conicOpenClassifyingMap_range K).trans (connectedComponent_eq hS)
  have hr : Set.range (C ≫ a.hom) = Set.range T.inclusion := by
    change Set.range (a.hom ∘ C) = Set.range (componentOpen K 4 T.tame T.fine T.point).ι
    rw [Set.range_comp, hC, Scheme.Opens.range_ι, componentOpen_coe]
    have hIm : a.hom '' connectedComponent S.point = connectedComponent (a.hom S.point) :=
      a.hom.homeomorph.image_connectedComponent S.point
    rw [hIm]
    exact congrArg connectedComponent hg
  let e := IsOpenImmersion.isoOfRangeEq (C ≫ a.hom) T.inclusion hr
  let f := e.hom
  have he : f ≫ T.inclusion = C ≫ a.hom := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let m : fullLevelScheme K 4 ⟶ Spec (.of K) := (fullLevelSchemeOver K 4 T.tame T.fine).hom
  have hm : a.hom ≫ m = m := schemeIso_over T.tame T.fine g
  have hf : f ≫ (T.base ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K (ConicOpenRing K))) := by
    change f ≫ T.inclusion ≫ m = _
    rw [← Category.assoc, he, Category.assoc, hm]
    exact conicOpenClassifyingMap_over K
  refine ⟨f.functionFieldAlgEquivOfIsOpenImmersion hf (RatFunc K), ?_⟩
  let U := universalFamily K 4 T.tame T.fine
  let i := U.baseChangeFunctorHom (Over.mk T.inclusion)
  have hj : T.inclusion.appTop (universalJ T.tame) = (markedFamily T).curve.j :=
    EllipticCurveGeom.appTop_j_of_isPullback i.isPullback i.zero_total
  let A := familyMap T.tame T.fine g
  have ha : a.hom.appTop (universalJ T.tame) = universalJ T.tame :=
    EllipticCurveGeom.appTop_j_of_isPullback A.isPullback A.zero_total
  have hh := congrArg (fun z : Spec (.of (ConicOpenRing K)) ⟶ fullLevelScheme K 4 =>
    z.appTop (universalJ T.tame)) he
  change f.appTop (T.inclusion.appTop (universalJ T.tame)) =
    C.appTop (a.hom.appTop (universalJ T.tame)) at hh
  rw [hj, ha] at hh
  let j : Γ(T.base, ⊤) := (markedFamily T).curve.j
  calc
    _ = conicOpenToRatFunc K ((Scheme.ΓSpecIso (.of (ConicOpenRing K))).hom (f.appTop j)) :=
      eq_eval_global_section T f hf j
    _ = _ := by
      have hh' : f.appTop j = C.appTop (universalJ T.tame) := hh
      rw [hh']
      exact (congrArg (conicOpenToRatFunc K) (conicOpenClassifyingMap_appTop_j K)).trans
        (conicOpenToRatFunc_j K)

/-- The actual map to the j-line has degree 24 on every marked tame level-four component. -/
theorem tameJ_degree_four :
    Module.finrank K⟮IgusaModularDegree.tameJ T⟯ T.base.functionField = 24 := by
  have h4 : (4 : K) ≠ 0 := by exact_mod_cast T.tame
  let : NeZero (2 : K) :=
    ⟨fun h => h4 (by rw [show (4 : K) = 2 * 2 by norm_num, h, zero_mul])⟩
  obtain ⟨e, he⟩ := exists_equiv_send_tameJ T
  have h := IgusaModularDegree.degree_pullback e.toAlgHom (IgusaModularDegree.tameJ T)
  change Module.finrank K⟮e (IgusaModularDegree.tameJ T)⟯ (RatFunc K) =
    Module.finrank K⟮IgusaModularDegree.tameJ T⟯ T.base.functionField *
      Module.finrank e.toAlgHom.fieldRange (RatFunc K) at h
  rwa [he, conic_j_degree, e.fieldRange_eq_top, IntermediateField.finrank_top, mul_one, eq_comm] at h

#print axioms exists_equiv_send_tameJ
#print axioms tameJ_degree_four

end
end IgusaLevelFour
