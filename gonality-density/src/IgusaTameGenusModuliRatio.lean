import IgusaTameGenusMarkedRatio
import IgusaTameCuspInertiaField
import IgusaFullLevelUniversal

/-! # The x-coordinate ratio on field-valued points of full-level moduli -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve WeierstrassCurve.Affine IgusaPrincipalMass IgusaFullLevelUniversal
open IgusaTameCuspInertia

namespace IgusaTameGenus

noncomputable section

universe u

variable {K F : Type u} [Field K] [Field F] {N : ℕ} [NeZero N]
variable {W V : WeierstrassCurve F} [W.IsElliptic] [V.IsElliptic]
variable {b : Spec (.of F) ⟶ Spec (.of K)}

attribute [local instance] Classical.decEq

private abbrev Model (W : WeierstrassCurve F) [W.IsElliptic] :=
  fieldModel W b

private abbrev Basis (W : WeierstrassCurve F) [W.IsElliptic] :=
  (ModuliProblem.gamma (Spec (.of K)) N).obj (op (Model (b := b) W))

/-- The basis evaluated in the affine point representation of its Weierstrass equation. -/
def basisPoint (α : Basis (N := N) (b := b) W) (v : ZMod N × ZMod N) :
    W.toAffine.Point :=
  (W.toEllipticCurveGeomPointsMulEquiv
    ((ModuliProblem.gammaEquiv (Model W) α).val (.ofAdd v))).toAdd

theorem basisPoint_add (α : Basis (N := N) (b := b) W) (v w : ZMod N × ZMod N) :
    basisPoint α (v + w) = basisPoint α v + basisPoint α w := by
  change (W.toEllipticCurveGeomPointsMulEquiv
    ((ModuliProblem.gammaEquiv (Model W) α).val (.ofAdd v * .ofAdd w))).toAdd = _
  rw [map_mul, map_mul]
  rfl

theorem basisPoint_injective (hN : (N : F) ≠ 0) (α : Basis (N := N) (b := b) W) :
    Function.Injective (basisPoint α) := by
  have h := ((Model (b := b) W).curve.isDrinfeldBasis_iff_injective hN).mp
    (ModuliProblem.gammaEquiv (Model W) α).property
  exact Multiplicative.toAdd.injective.comp (W.toEllipticCurveGeomPointsMulEquiv.injective.comp
    (h.comp Multiplicative.ofAdd.injective))

private theorem basisPoint_ne_zero (hN : (N : F) ≠ 0) (α : Basis (N := N) (b := b) W)
    {v : ZMod N × ZMod N} (hv : v ≠ 0) : basisPoint α v ≠ 0 := by
  have hzero : basisPoint α 0 = 0 := by
    change (W.toEllipticCurveGeomPointsMulEquiv ((ModuliProblem.gammaEquiv (Model W) α).val 1)).toAdd = 0
    rw [map_one, map_one]
    rfl
  exact fun h => hv (basisPoint_injective hN α (h.trans hzero.symm))

private theorem projModelPoint_of_affine {U : WeierstrassCurve F} [U.IsElliptic]
    {x y : F} (h : U.toAffine.Nonsingular x y) :
    (U.projModelPointsEquiv.symm (.some x y h)).val = U.projModelAffinePoint h.1 := by
  let q : {p : Spec (.of F) ⟶ U.projModel // p ≫ U.projModelOver = 𝟙 _} :=
    ⟨U.projModelAffinePoint h.1, U.projModelAffinePoint_projModelOver h.1⟩
  let he : (U.toProjective.map (RingHom.id F)).Equation ![x, y, 1] :=
    (Projective.equation_some _ _).mpr h.1
  let hu : IsUnit (![x, y, 1] (2 : Fin 3)) := by simp
  let r : {p : Spec (.of F) ⟶ U.projModel // p ≫ U.projModelOver = 𝟙 _} :=
    ⟨U.projModelPoint (RingHom.id F) he hu, by simp⟩
  have hr : q = r := Subtype.ext (projModelAffinePoint_def h.1)
  have H : U.projModelPointsEquiv q = .some x y h := by
    rw [hr]
    exact (projModelPointsEquiv_projModelPoint U he hu).trans
      (Projective.Point.toAffine_some ((Projective.nonsingular_some _ _).mpr h))
  exact congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr H.symm)

private theorem affineX_basisPoint_map (σ : Model (b := b) W ⟶ Model (b := b) V)
    (hbase : σ.base = 𝟙 _) (α : Basis (N := N) (b := b) W) (β : Basis (N := N) (b := b) V)
    (hmark : (ModuliProblem.gamma (Spec (.of K)) N).map σ.op β = α) :
    ∃ (u r : F), u ≠ 0 ∧ ∀ v, basisPoint α v ≠ 0 → basisPoint β v ≠ 0 →
      affineX (basisPoint β v) = u * affineX (basisPoint α v) + r := by
  have hbaseIso : IsIso σ.base := hbase.symm ▸ inferInstanceAs (IsIso (𝟙 _))
  have htotalIso : IsIso σ.total := σ.isPullback.isIso_fst_of_isIso
  let e := W.toEllipticCurveGeomIso.symm ≪≫ asIso σ.total ≪≫ V.toEllipticCurveGeomIso
  have hs : σ.total ≫ V.toEllipticCurveGeom.structureMap = W.toEllipticCurveGeom.structureMap := by
    have H := σ.isPullback.w
    rw [hbase, Category.comp_id] at H
    exact H
  have hz : W.toEllipticCurveGeom.zero ≫ σ.total = V.toEllipticCurveGeom.zero := by
    have H := σ.zero_total
    rw [hbase, Category.id_comp] at H
    exact H
  have he : e.hom ≫ V.projModelOver = W.projModelOver := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
      toEllipticCurveGeomIso_hom_projModelOver, hs]
    rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
  have he₀ : W.projModelZero ≫ e.hom = V.projModelZero := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom]
    rw [← Category.assoc, ← Category.assoc, ← zero_toEllipticCurveGeomIso_hom,
      Category.assoc (W.toEllipticCurveGeom.zero) _, Iso.hom_inv_id, Category.comp_id, hz,
      zero_toEllipticCurveGeomIso_hom]
  obtain ⟨u, r, hu, hchange⟩ := exists_affineX_change_of_projModelIso e he he₀
  refine ⟨u, r, hu, ?_⟩
  intro v hv hv'
  let A := (ModuliProblem.gammaEquiv (Model W) α).val (.ofAdd v)
  let B := (ModuliProblem.gammaEquiv (Model V) β).val (.ofAdd v)
  have heq : A = EllipticCurveGeom.pointsPullback σ.isPullback σ.zero_total B := by
    have H := congrArg (fun t => (ModuliProblem.gammaEquiv (Model W) t).val (.ofAdd v)) hmark
    rw [ModuliProblem.gammaEquiv_map, MonoidHom.comp_apply] at H
    exact H.symm
  have hsection := (EllipticCurveGeom.eq_pointsPullback_iff σ.isPullback σ.zero_total).mp heq
  rw [hbase, Category.id_comp] at hsection
  have hA : A = W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (basisPoint α v)) :=
    (W.toEllipticCurveGeomPointsMulEquiv.symm_apply_apply _).symm
  have hB : B = V.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (basisPoint β v)) :=
    (V.toEllipticCurveGeomPointsMulEquiv.symm_apply_apply _).symm
  cases hP : basisPoint α v with
  | zero => exact False.elim (hv (hP.trans Point.zero_def.symm))
  | some x y h =>
    cases hQ : basisPoint β v with
    | zero => exact False.elim (hv' (hQ.trans Point.zero_def.symm))
    | some x' y' h' =>
      rw [hA, hB, hP, hQ, toEllipticCurveGeomPointsMulEquiv_symm_apply_left,
        toEllipticCurveGeomPointsMulEquiv_symm_apply_left]
        at hsection
      simp only [toAdd_ofAdd] at hsection
      rw [projModelPoint_of_affine, projModelPoint_of_affine] at hsection
      have hh : W.projModelAffinePoint h.1 ≫ e.hom = V.projModelAffinePoint h'.1 := by
        simpa only [e, Category.assoc, Iso.trans_hom, Iso.symm_hom, asIso_hom, Iso.inv_hom_id,
          Category.comp_id] using
          congrArg (· ≫ V.toEllipticCurveGeomIso.hom) hsection
      simpa only [affineX_some] using hchange h.1 h'.1 hh

/-- A field-valued point of the actual fine scheme determines the value of the marked ratio,
independently of the chosen Weierstrass equations. -/
theorem markedXRatio_eq_of_classify (hN : (N : K) ≠ 0) (hF : (N : F) ≠ 0) (hlevel : 4 ≤ N)
    (α : Basis (N := N) (b := b) W) (β : Basis (N := N) (b := b) V)
    (hc : classifyFullLevel α = classifyFullLevel β) :
    markedXRatio (basisPoint α (1, 0)) (basisPoint α (0, 1)) =
      markedXRatio (basisPoint β (1, 0)) (basisPoint β (0, 1)) := by
  obtain ⟨g, ⟨hg, hg'⟩, _⟩ := existsUnique_universalFamily K N hN (by omega) α
  obtain ⟨f, ⟨hf, hf'⟩, _⟩ := existsUnique_universalFamily K N hN (by omega) β
  let σ := EllObj.Hom.lift f g (𝟙 (Spec (.of F))) (by rw [Category.id_comp, hf, hg, hc])
  have hσ : (ModuliProblem.gamma (Spec (.of K)) N).map σ.op β = α := by
    rw [← hf', ← CategoryTheory.types_comp_apply, ← Functor.map_comp, ← op_comp]
    have he : σ ≫ f = g := EllObj.Hom.lift_comp _ _ _ _
    rw [he]
    exact hg'
  obtain ⟨u, r, hu, hchange⟩ := affineX_basisPoint_map σ rfl α β hσ
  let : Fact (1 < N) := ⟨by omega⟩
  have h₁ : ((1, 0) : ZMod N × ZMod N) ≠ 0 := by simp
  have h₂ : ((0, 1) : ZMod N × ZMod N) ≠ 0 := by simp
  have h₃ : ((2, 0) : ZMod N × ZMod N) ≠ 0 := by
    have h : (2 : ZMod N) ≠ 0 := by
      intro h
      have hd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    simpa using h
  have hx := hchange (1, 0) (basisPoint_ne_zero hF α h₁) (basisPoint_ne_zero hF β h₁)
  have hy := hchange (0, 1) (basisPoint_ne_zero hF α h₂) (basisPoint_ne_zero hF β h₂)
  have hs := hchange (2, 0) (basisPoint_ne_zero hF α h₃) (basisPoint_ne_zero hF β h₃)
  have hα : basisPoint α (1, 0) + basisPoint α (1, 0) = basisPoint α (2, 0) := by
    rw [← basisPoint_add]
    simp [one_add_one_eq_two]
  have hβ : basisPoint β (1, 0) + basisPoint β (1, 0) = basisPoint β (2, 0) := by
    rw [← basisPoint_add]
    simp [one_add_one_eq_two]
  unfold markedXRatio
  rw [hα, hβ, hx, hy, hs, affineCoordinateRatio_eq _ _ _ _ _ hu]

#print axioms markedXRatio_eq_of_classify

end

end IgusaTameGenus
