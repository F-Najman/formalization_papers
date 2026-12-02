import IgusaTameCuspInertiaField
import IgusaTameForgetOne

/-! # The full markings over a fixed point of the fine `Y₁` scheme -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open WeierstrassCurve WeierstrassCurve.Affine NajmanSupersingular.YOneModel
open IgusaTameAction IgusaPrincipalMass IgusaFullLevelUniversal
open IgusaTameCuspInertia IgusaTameForgetOne

namespace IgusaGenericOrientation
noncomputable section
universe u

attribute [local instance] Classical.decEq

variable {K : Type u} [Field K] {N : ℕ} [NeZero N] (hN : (N : K) ≠ 0) (h4 : 4 ≤ N)

private abbrev P := gamma (Spec (.of K)) N
private abbrev Q := gammaOneNaive (Spec (.of K)) N
private abbrev h3 := (by decide : 3 ≤ 4).trans h4
private abbrev R := universalRepresentableBy K N hN (h3 h4)
private abbrev S := gammaOneNaiveRepresentableBy (B := Spec (.of K)) h4
private abbrev V := levelFamily N (Spec (.of K))
private abbrev forget := forgetOne K N hN h4

private abbrev forgetTransformation : P (K := K) (N := N) ⟶ Q (K := K) (N := N) :=
  gammaToGammaNaive (Spec (.of K)) N
    (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hN) ≫
    gammaNaiveToGammaOneNaive (Spec (.of K)) N

private abbrev f := forgetFamilyHom (R hN h4) (S (K := K) h4) (forgetTransformation hN)

/-- Forgetting the second generator commutes with pulling back the full marking. -/
theorem firstMark_map {E E' : EllObj (Spec (.of K))} (q : E ⟶ E')
    (α : (P (K := K) (N := N)).obj (op E')) :
    firstMark hN ((P (K := K) (N := N)).map q.op α) =
      (Q (K := K) (N := N)).map q.op (firstMark hN α) :=
  congrArg (fun t ↦ t α) ((forgetTransformation hN).naturality q.op)

private theorem restrict_universal {E : EllObj (Spec (.of K))}
    (g : E ⟶ universalFamily K N hN (h3 h4)) :
    (S (K := K) h4).homEquiv (g ≫ f hN h4) = firstMark hN ((R hN h4).homEquiv g) := by
  let β := (R hN h4).homEquiv (𝟙 _)
  have hf : (S (K := K) h4).homEquiv (f hN h4) = firstMark hN β :=
    (S (K := K) h4).homEquiv.apply_symm_apply _
  rw [(S (K := K) h4).homEquiv_comp, hf, (R hN h4).homEquiv_eq, firstMark_map]

private theorem classify_R {E : EllObj (Spec (.of K))}
    (g : E ⟶ universalFamily K N hN (h3 h4)) :
    classifyFullLevel ((R hN h4).homEquiv g) = g.base := by
  obtain ⟨k, hk, -⟩ := existsUnique_universalFamily K N hN (h3 h4) ((R hN h4).homEquiv g)
  have hu : (R hN h4).homEquiv (𝟙 _) = universalMark K N hN (h3 h4) := by
    change (fineFullLevel K N hN (h3 h4)).2.homEquiv
      (𝟙 _ ≫ (fineFullLevel K N hN (h3 h4)).1.baseChangeFunctorHom
        (Over.mk (fineBaseIso K N hN (h3 h4)).inv)) = _
    rw [Category.id_comp, (fineFullLevel K N hN (h3 h4)).2.homEquiv_eq]
    rfl
  have hkg : k = g := by
    apply (R hN h4).homEquiv.injective
    rw [(R hN h4).homEquiv_eq, hu]
    exact hk.2
  exact hk.1.symm.trans (congrArg EllObj.Hom.base hkg)

include h4 in
/-- A classifying map over a fixed first marking determines the full marking on the same
elliptic family. -/
theorem mark_eq_of_classify_of_firstMark_eq {E : EllObj (Spec (.of K))}
    {α β : (P (K := K) (N := N)).obj (op E)}
    (hc : classifyFullLevel α = classifyFullLevel β) (hm : firstMark hN α = firstMark hN β) :
    α = β := by
  let g := (R hN h4).homEquiv.symm α
  let k := (R hN h4).homEquiv.symm β
  have hg : (R hN h4).homEquiv g = α := (R hN h4).homEquiv.apply_symm_apply α
  have hk : (R hN h4).homEquiv k = β := (R hN h4).homEquiv.apply_symm_apply β
  have hcomp : g ≫ f hN h4 = k ≫ f hN h4 := by
    apply (S (K := K) h4).homEquiv.injective
    rw [restrict_universal, restrict_universal, hg, hk, hm]
  have hb : g.base = k.base := (classify_R hN h4 g).symm.trans
    ((congrArg classifyFullLevel hg).trans (hc.trans
      ((congrArg classifyFullLevel hk).symm.trans (classify_R hN h4 k))))
  exact hg.symm.trans ((congrArg (R hN h4).homEquiv
    (EllObj.hom_ext_of_comp (f hN h4) hcomp hb)).trans hk)

/-- Every morphism to the full-level scheme above a given first marking comes from a
full marking on that particular elliptic family. -/
theorem exists_mark_of_forgetOne_fibre_family {E : EllObj (Spec (.of K))}
    (s : E ⟶ V (K := K) (N := N)) (a : E.base ⟶ fullLevelScheme K N)
    (ha : a ≫ forget hN h4 = s.base) :
    ∃ α : (P (K := K) (N := N)).obj (op E), classifyFullLevel α = a ∧
      firstMark hN α = (S (K := K) h4).homEquiv s := by
  let g := EllObj.Hom.lift (f hN h4) s a ha
  refine ⟨(R hN h4).homEquiv g, classify_R hN h4 g, ?_⟩
  rw [← restrict_universal, show g ≫ f hN h4 = s from EllObj.Hom.lift_comp _ _ _ _]

variable {F L : Type u} [Field F] [Field L] [Algebra F L]

/-- An equation and a morphism to the universal first-marked family over a field-valued point.
The elliptic curve over `L` in the corresponding fibre is the base change of this equation. -/
theorem exists_model_at_firstMark (c : Spec (.of F) ⟶ geometricCurve N K) :
    ∃ (W : WeierstrassCurve F) (_ : W.IsElliptic)
      (s : fieldModel W (c ≫ structureMap N K) ⟶ V (K := K) (N := N)), s.base = c := by
  let U := V (K := K) (N := N)
  let E := U.baseChangeFunctor.obj (Over.mk c)
  let q := U.baseChangeFunctorHom (Over.mk c)
  obtain ⟨W, hW, e, he, h₀⟩ := E.curve.exists_iso_toEllipticCurveGeom
  let : W.IsElliptic := hW
  let k : fieldModel W (c ≫ structureMap N K) ⟶ E :=
    { base := 𝟙 _
      base_structureMap := Category.id_comp _
      total := e.hom
      isPullback := by
        change IsPullback e.hom W.toEllipticCurveGeom.structureMap E.curve.structureMap
          (𝟙 (Spec (.of F)))
        exact IsPullback.of_horiz_isIso (fst := e.hom) (g := 𝟙 (Spec (.of F)))
          ⟨he.trans (Category.comp_id _).symm⟩
      zero_total := h₀.trans (Category.id_comp _).symm }
  exact ⟨W, hW, k ≫ q, Category.id_comp c⟩

variable {W : WeierstrassCurve F} [W.IsElliptic] (b : Spec (.of F) ⟶ Spec (.of K))

/-- The base-change map from a Weierstrass model over an extension field to the model
of definition. -/
def modelProjection : extensionModel (L := L) W b ⟶ fieldModel W b :=
  { base := extBase
    base_structureMap := rfl
    total := (W.baseChange L).toEllipticCurveGeomIso.hom ≫
      W.projModelBaseChange (algebraMap F L) ≫ W.toEllipticCurveGeomIso.inv
    isPullback := W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap F L)
    zero_total := W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap F L) }

/-- The projection to the model of definition is unchanged by coefficient automorphisms. -/
theorem extensionAut_comp_modelProjection (σ : L →ₐ[F] L) :
    extensionAut W b σ ≫ modelProjection b = modelProjection b := by
  unfold extensionAut
  exact EllObj.Hom.lift_comp _ _ _ _

#print axioms mark_eq_of_classify_of_firstMark_eq
#print axioms exists_mark_of_forgetOne_fibre_family
#print axioms exists_model_at_firstMark

end
end IgusaGenericOrientation
