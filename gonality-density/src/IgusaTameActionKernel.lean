import IgusaPrincipalSignQuotient
import IgusaAuxiliaryModuliCoarseTame
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ

/-! # The kernel on rational functions of the tame level action -/
open AlgebraicGeometry CategoryTheory Opposite IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open ModuliProblem IgusaTameAction IgusaPrincipalMass IgusaFullLevelUniversal
open IgusaGonality IgusaMarkedTower IgusaAuxiliaryModuli NajmanSupersingular
open scoped MatrixGroups IntermediateField
namespace IgusaTameKernel
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem eq_id_of_pullback {X : Scheme} [IsIntegral X] [IsAffine X]
    (f : X ⟶ X) [IsDominant f] (h : ∀ z, f.functionFieldMap z = z) : f = 𝟙 _ := by
  have ha : f.appTop = Scheme.Hom.appTop (𝟙 X) := by
    ext a
    apply X.germToFunctionField_injective ⊤
    have H := congrArg (fun t : Γ(X, ⊤) ⟶ X.functionField => t a)
      (f.germToFunctionField_functionFieldMap ⊤)
    exact H.symm.trans (h _)
  apply (cancel_mono X.toSpecΓ).mp
  rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, ha]

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]
    (T : Mark K p N)
local notation "hs" => Theorem12.tameComponent_stable T
local notation "ρ" => T.tameFieldAction hs
local notation "X" => Spec (CommRingCat.of K)

variable (W : WeierstrassCurve K) [W.IsElliptic]
private abbrev Marks := (gamma X N).obj (op (weierstrassEllObj W))
variable (α : Marks (N := N) W)

private theorem classify_change_of_kernel
    (hc : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) (g : (ρ).ker) :
    classifyFullLevel (changeMark (Matrix.SpecialLinearGroup.toGL g.1.2) α) =
      classifyFullLevel α := by
  let : IsAffine T.base := component_affine K N T.tame T.fine T.point
  let f := (componentIso T.tame T.fine T.point hs g.1.2).hom
  have hf : f = 𝟙 _ := eq_id_of_pullback f
    (fun z => congrArg (fun a : T.base.functionField ≃ₐ[K] T.base.functionField => a z) g.property)
  let x := componentSection T α hc
  have hx := componentSection_inclusion T α hc
  have hg := componentMap_over T.tame T.fine T.point hs g.1.2
  rw [classify_changeMark T.tame T.fine,  ← hx, Category.assoc, ← hg, ← Category.assoc]
  change (x ≫ f) ≫ T.inclusion = _
  rw [hf, Category.comp_id]

private theorem exists_vertical (g : (ρ).ker)
    (hc : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    ∃ a : VerticalAut (weierstrassEllObj W),
      (gamma X N).map a.val.asIso.hom.op α = changeMark (Matrix.SpecialLinearGroup.toGL g.1.2) α := by
  have h := (classify_change_of_kernel T W α hc g).trans (Category.id_comp _).symm
  obtain ⟨f, hf, he⟩ := (classifyFullLevel_eq_iff T.tame T.fine rfl rfl _ α (𝟙 _)).mp h
  have : IsIso f := (EllObj.isIso_iff_isIso_base _ _).mpr (hf ▸ inferInstanceAs (IsIso (𝟙 X)))
  exact ⟨⟨Aut.of (asIso f), Aut.ext (Iso.ext hf)⟩,he⟩

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
include T in
private theorem changeMark_injective :
    Function.Injective (fun g : GL (Fin 2) (ZMod N) => changeMark g α) := by
  intro g h he
  apply mul_inv_eq_one.mp
  apply IgusaAuxiliaryTameOrbit.eq_one_of_changeMark_eq_self T.tame (𝟙 X) W.toEllipticCurveGeom α
  exact (changeMark_mul g h⁻¹ α).trans ((congrArg (changeMark h⁻¹) he).trans
    ((changeMark_mul h h⁻¹ α).symm.trans (by rw [mul_inv_cancel, changeMark_one])))

private theorem card_kernel_le (h₀ : W.j ≠ 0) (h₁ : W.j ≠ 1728)
    (hc : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    Nat.card (ρ).ker ≤ 2 := by
  let v (g : (ρ).ker) := (exists_vertical T W α g hc).choose
  have hv : Function.Injective v := by
    intro g h he
    have hm := congrArg (fun a : VerticalAut (weierstrassEllObj W) =>
      (gamma X N).map a.val.asIso.hom.op α) he
    rw [(exists_vertical T W α g hc).choose_spec, (exists_vertical T W α h hc).choose_spec] at hm
    have hg := changeMark_injective T W α hm
    apply Subtype.ext
    have : Subsingleton (ZMod (p^0))ˣ := by rw [pow_zero]; infer_instance
    apply Prod.ext (Subsingleton.elim _ _)
    exact Matrix.SpecialLinearGroup.toGL_injective hg
  let e := (autGroupEquivVerticalAut W).symm.trans (W.autGroupMulEquiv h₀ h₁).toEquiv
  have h := Nat.card_le_card_of_injective (fun a => e (v a)) (e.injective.comp hv)
  simpa using h

/-- A nonexceptional elliptic curve can be fully marked on any specified
component of a tame level at least four. -/
private theorem nonexceptional_test_mark (h4 : 4 ≤ N) :
    ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic) (α : Marks (N := N) W),
      W.j ≠ 0 ∧ W.j ≠ 1728 ∧ classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point := by
  classical
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset ({0,1728} : Finset K)
  have hj' : j ≠ 0 ∧ j ≠ 1728 := by simpa using hj
  let W := WeierstrassCurve.ofJ j
  let E := W.toEllipticCurveGeom
  obtain ⟨φ,hφ⟩ := E.exists_isFiberwiseInjective T.tame
  let α : Marks (N := N) W := (gammaNaiveToGamma X N).app _
    ((naiveLevelEquiv (weierstrassEllObj W)).symm ⟨φ,hφ⟩)
  obtain ⟨c,hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) T.tame h4
  obtain ⟨d,hd⟩ := IgusaTameComponents.diagonal_moves_into T.tame T.fine hc
    (classifyFullLevel α (closedPoint K)) T.point
  refine ⟨W,inferInstance,changeMark (IgusaTameComponents.secondDiagonal N d) α,
    ?_,?_,?_⟩
  · simpa [W, WeierstrassCurve.ofJ_j] using hj'.1
  · simpa [W, WeierstrassCurve.ofJ_j] using hj'.2
  · rwa [classify_changeMark T.tame T.fine]

private theorem kernel_of_test_mark (W : WeierstrassCurve K) [W.IsElliptic]
    (α : Marks (N := N) W) (h₀ : W.j ≠ 0) (h₁ : W.j ≠ 1728)
    (hc : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    (ρ).ker = IgusaAuxiliaryCurve.signs p 0 N := by
  have hh := card_kernel_le T W α h₀ h₁ hc
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · exact Subgroup.zpowers_le.mpr (T.tameFieldAction_sign hs)
  · have ho : orderOf (diagonalSign p 0 N) = 2 := by
      apply orderOf_eq_prime _ (diagonalSign_ne_one T.fine)
      ext <;> simp [diagonalSign, sq]
    rwa [IgusaAuxiliaryCurve.signs, Nat.card_zpowers, ho]

/-- The diagonal signs are the full tame kernel on every fine component. A
nonexceptional marking at level N² restricts to the prescribed component at N. -/
theorem tame_kernel_all : (ρ).ker = IgusaAuxiliaryCurve.signs p 0 N := by
  let h : N ∣ N*N := dvd_mul_right _ _
  have hn := T.fine
  have h4 : 4 ≤ N*N := by nlinarith
  obtain ⟨S, hS⟩ := IgusaAuxiliaryCommon.exists_reduceMark_eq T h
    (by simpa only [Nat.cast_mul] using mul_ne_zero T.tame T.tame) (by omega)
  obtain ⟨W,i,α,h₀,h₁,hα⟩ := nonexceptional_test_mark S h4
  let f := forgetLevel h T.tame S.tame T.fine S.fine
  have hp : f S.point = T.point :=
    (reduceMark_point S h T.tame T.fine).symm.trans (congrArg Mark.point hS)
  refine kernel_of_test_mark T W ((restrictLevel h T.tame S.tame).app _ α) h₀ h₁ ?_
  rw [← classify_forgetLevel h T.tame S.tame T.fine S.fine, ← hp]
  exact f.continuous.mapsTo_connectedComponent S.point hα

/-- At level at least four one can test the action directly on this component. -/
theorem tame_kernel (h4 : 4 ≤ N) : (ρ).ker = IgusaAuxiliaryCurve.signs p 0 N := by
  obtain ⟨W,i,α,h₀,h₁,hc⟩ := nonexceptional_test_mark T h4
  exact kernel_of_test_mark T W α h₀ h₁ hc

#print axioms tame_kernel_all
#print axioms tame_kernel
end
end IgusaTameKernel
