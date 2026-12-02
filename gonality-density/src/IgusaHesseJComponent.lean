import IgusaHesseJDegree
import IgusaModularJDegree

/-! # The j-degree on the actual tame level-three component -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry Polynomial
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaMarkedTower
open IgusaAuxiliaryOrdinary IgusaModularDegree
open WeierstrassCurve
open scoped IntermediateField

namespace IgusaHesseJ

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (T : Mark K p 3)

private abbrev R := ULift.{0} WeierstrassCurve.UniversalLevelThree.Ring
private abbrev W : WeierstrassCurve R := WeierstrassCurve.UniversalLevelThree.curveULift
private abbrev C := W.toEllipticCurveGeom

private abbrev paramMap : T.base ⟶ Spec (.of R) :=
  componentInclusion K 3 T.tame T.fine T.point ≫
    (IgusaHesseComponent.fullLevelIsoHesse T.tame).hom ≫ prod.snd

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem markedFamily_j_eq :
    (markedFamily T).curve.j = (paramMap T).appTop C.j := by
  let i := componentInclusion K 3 T.tame T.fine T.point
  let e := (IgusaHesseComponent.fullLevelIsoHesse T.tame).hom
  change (((C.baseChange (prod.snd : Spec (.of K) ⨯ _ ⟶ _)).baseChange e).baseChange i).j =
    (paramMap T).appTop C.j
  simp only [EllipticCurveGeom.j_baseChange, paramMap, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]
  rfl

private theorem coordinate_j_map {L : Type} [Field L] {l : L} (g : R →+* L)
    (hg : g WeierstrassCurve.UniversalLevelThree.parameterULift = l)
    [(levelThreeNormalForm l).IsElliptic] :
    g W.j = (levelThreeNormalForm l).j := by
  have h : W.map g = levelThreeNormalForm l := by
    rw [WeierstrassCurve.UniversalLevelThree.map_curveULift, hg]
  let : (W.map g).IsElliptic := h.symm ▸ inferInstanceAs (levelThreeNormalForm l).IsElliptic
  rw [← WeierstrassCurve.map_j]
  have j_eq {U V : WeierstrassCurve L} [U.IsElliptic] [V.IsElliptic] (hUV : U = V) : U.j = V.j := by
    subst V
    rfl
  exact j_eq h

omit [Fact p.Prime] [CharP K p] in
/-- Under a component parameterization the actual universal elliptic family's j-function
is the explicit Hesse rational function. -/
theorem exists_tameJ_equiv :
    ∃ e : T.base.functionField ≃ₐ[K] RatFunc K, e (tameJ T) = rationalJ K := by
  let q : K[X] := X ^ 3 - 1
  let A := IgusaHesseComponent.ParameterRing K
  have hn : q ≠ 0 := by
    simpa [q] using X_pow_sub_C_ne_zero (R := K) (n := 3) (by decide) 1
  have hu : IsUnit (algebraMap K[X] (RatFunc K) q) :=
    isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne_iff.mpr hn)
  let l : A →+* RatFunc K := IsLocalization.Away.lift q hu
  let : Algebra A (RatFunc K) := l.toAlgebra
  let : IsScalarTower K[X] A (RatFunc K) := IsScalarTower.of_algebraMap_eq'
    (IsLocalization.Away.lift_comp q hu).symm
  let : IsScalarTower K A (RatFunc K) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply K K[X] A, ← IsScalarTower.algebraMap_apply K[X] A (RatFunc K),
      ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
  let : IsFractionRing A (RatFunc K) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers q) A (RatFunc K)
  obtain ⟨a, ha⟩ := IgusaHesseComponent.existsHesseRoot (K := K)
  obtain ⟨e, g, hover, hparam, hg⟩ :=
    IgusaHesseComponent.exists_parameterLine_componentIso T.tame ha T.point
  let ι : Spec (.of A) ⟶ T.base := e.hom
  have hι : ι ≫ (T.base ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K A)) := hover
  have ht : ι ≫ paramMap T = Spec.map (CommRingCat.ofHom g) := hparam
  let eq := ι.functionFieldAlgEquivOfIsOpenImmersion hι (RatFunc K)
  let : Nonempty (ι ''ᵁ ⊤) := ⟨⟨ι (genericPoint (Spec (.of A))), ⟨_, trivial, rfl⟩⟩⟩
  let s := (paramMap T).appLE ⊤ (ι ''ᵁ ⊤) (by simp) C.j
  have hs : T.base.germToFunctionField (ι ''ᵁ ⊤) s = tameJ T := by
    rw [tameJ, markedFamily_j_eq]
    dsimp only [s, Scheme.Hom.appLE, CommRingCat.comp_apply]
    exact T.base.presheaf.germ_res_apply _ _ _ _
  refine ⟨eq, ?_⟩
  rw [← hs]
  change ι.functionFieldAlgEquivOfIsOpenImmersion hι (RatFunc K)
    (T.base.germToFunctionField (ι ''ᵁ ⊤) s) = _
  rw [Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion_germToFunctionField]
  rw [Scheme.ΓSpecIso_appIso_hom_appLE ι (paramMap T) (CommRingCat.ofHom g) ht]
  rw [WeierstrassCurve.j_toEllipticCurveGeom, Iso.inv_hom_id_apply]
  let r : R →+* RatFunc K := (algebraMap A (RatFunc K)).comp g
  change r W.j = _
  have hr : r WeierstrassCurve.UniversalLevelThree.parameterULift = RatFunc.X := by
    change algebraMap A (RatFunc K) (g _) = _
    rw [hg, ← IsScalarTower.algebraMap_apply K[X] A (RatFunc K), RatFunc.algebraMap_X]
  let : (levelThreeNormalForm (RatFunc.X : RatFunc K)).IsElliptic := generic_elliptic K T.tame
  rw [coordinate_j_map r hr]
  exact normalForm_j_eq_rationalJ K T.tame

omit [Fact p.Prime] [CharP K p] in
/-- The actual j-function on every marked tame level-three component has degree twelve. -/
theorem tameJ_degree : Module.finrank K⟮tameJ T⟯ T.base.functionField = 12 := by
  obtain ⟨e, he⟩ := exists_tameJ_equiv T
  have H := degree_pullback e.toAlgHom (tameJ T)
  change Module.finrank K⟮e (tameJ T)⟯ (RatFunc K) =
    Module.finrank K⟮tameJ T⟯ T.base.functionField * Module.finrank e.toAlgHom.fieldRange (RatFunc K) at H
  rw [he, rationalJ_degree K T.tame, e.fieldRange_eq_top, IntermediateField.finrank_top, mul_one] at H
  exact H.symm

#print axioms exists_tameJ_equiv
#print axioms tameJ_degree

end

end IgusaHesseJ
