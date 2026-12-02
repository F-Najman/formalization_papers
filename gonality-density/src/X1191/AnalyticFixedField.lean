import X1191.CuspCount
import TauCeti.Analysis.Complex.RiemannSurface.Descent
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Basic

/-! Intermediate analytic modular curves as fixed fields inside the principal-level field. -/

open Matrix MulAction MulOpposite CongruenceSubgroup TauCeti TauCeti.RiemannSurface
open Subgroup.CompactifiedQuotient
open scoped MatrixGroups Pointwise Manifold

namespace X1191.AnalyticFixedField
noncomputable section

abbrev FieldOf (H : Subgroup SL(2,ℤ)) :=
  MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient

variable {N : ℕ} [NeZero N] {H : Subgroup SL(2,ℤ)}

/-- The upper-half-plane criterion for a full-level function to descend to an intermediate
quotient. This applies to every subgroup containing Γ(N). -/
theorem range_iff (h : Gamma N ≤ H) (F : FieldOf (Gamma N)) :
    F ∈ (Subgroup.compactifiedQuotientComap (Subgroup.map_mono h : (Gamma N).map sl2zToPSL2R ≤
      H.map sl2zToPSL2R)).fieldRange ↔
    ∀ γ ∈ H, unop (modularFunctionAction N γ) F = F := by
  let hle : (Gamma N).map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono h
  have hin (γ : SL(2,ℤ)) (hγ : γ ∈ H) (τ : UpperHalfPlane) :
      (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) _) (γ • τ)) = Quotient.mk _ τ :=
    Quotient.sound <| orbitRel_apply.mpr ⟨⟨sl2zToPSL2R γ, γ, hγ, rfl⟩,
      UpperHalfPlane.sl2zToPSL2R_smul γ τ⟩
  rw [AlgHom.mem_fieldRange]
  constructor
  · rintro ⟨G, rfl⟩ γ hγ
    apply meromorphicFunction_ext
    intro τ
    rw [modularFunctionAction_apply_ofQuotient]
    simp only [Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient,
      TauCeti.Setoid.map_of_le_mk, hin γ hγ]
  · intro hF
    have : ((Gamma N).map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) :=
      Subgroup.IsFiniteRelIndex.map _ Subgroup.isFiniteRelIndex_of_finiteIndex
    have : CompactSpace ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
      (Gamma N).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
    let β := Fuchsian.compactifiedQuotientFiniteHolomorphicMap hle
    have hfiber (x y) (hxy : β x = β y) : F x = F y := by
      apply β.apply_eq_of_apply_eq_of_finite F.mdifferentiable.continuous
        (Set.finite_range (ofCusp (Γ := (Gamma N).map sl2zToPSL2R))) _ hxy
      intro a ha b hb hab
      cases a with
      | ofCusp P => exact False.elim (ha ⟨P,rfl⟩)
      | ofQuotient p =>
      cases b with
      | ofCusp P => exact False.elim (hb ⟨P,rfl⟩)
      | ofQuotient q =>
      induction p using Quotient.inductionOn with | _ τ =>
      induction q using Quotient.inductionOn with | _ υ =>
      simp only [β, Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap] at hab
      rw [Subgroup.compactifiedQuotientMap_ofQuotient, Subgroup.compactifiedQuotientMap_ofQuotient] at hab
      have ho := ofQuotient_injective hab
      rw [TauCeti.Setoid.map_of_le_mk, TauCeti.Setoid.map_of_le_mk] at ho
      obtain ⟨⟨_, γ, hγ, rfl⟩, he⟩ := orbitRel_apply.mp (Quotient.exact ho)
      change sl2zToPSL2R γ • υ = τ at he
      rw [UpperHalfPlane.sl2zToPSL2R_smul] at he
      rw [← he, ← modularFunctionAction_apply_ofQuotient, hF γ hγ]
    obtain ⟨G, hG, hcomp⟩ := β.exists_mdifferentiable_comp_eq F.mdifferentiable hfiber
    have hfinite : G ≠ fun _ ↦ OnePoint.infty := by
      intro he
      exact F.ne_infty' (by change (⇑F) = _; rw [← hcomp, he]; rfl)
    refine ⟨⟨G, hG, hfinite⟩, MeromorphicFunction.ext fun x ↦ ?_⟩
    rw [Subgroup.compactifiedQuotientComap_apply]
    change G (Subgroup.compactifiedQuotientMap hle x) = F x
    simpa only [Function.comp_apply, β, Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]
      using congrFun hcomp x

/-- The full-level fixed field for the image of H is the field of its compact modular quotient. -/
theorem fixedField_eq (h : Gamma N ≤ H) :
    IntermediateField.fixedField (H.map (modularFunctionAction N)).unop =
      (Subgroup.compactifiedQuotientComap (Subgroup.map_mono h : (Gamma N).map sl2zToPSL2R ≤
        H.map sl2zToPSL2R)).fieldRange := by
  ext F
  rw [IntermediateField.mem_fixedField_iff, range_iff h]
  constructor
  · intro hf γ hγ
    exact hf _ ⟨γ,hγ,op_unop _⟩
  · rintro hf g ⟨γ,hγ,hg⟩
    rw [← unop_op g, ← hg]
    exact hf γ hγ

theorem principal_le_upper : Gamma 191 ≤ CuspCount.group := by
  intro g hg
  obtain ⟨ha,hc,hb,hd⟩ := Gamma_mem.mp hg
  exact (CuspWidths.mem_gammaUpperOne _ _).mpr ⟨ha,hd,hc⟩

/-- Changing between the Γ¹ and Γ₁ conventions is a complex field isomorphism. -/
def toGammaOne : FieldOf CuspCount.group ≃ₐ[ℂ] FieldOf (Gamma1 191) :=
  Subgroup.compactifiedQuotientConjComap CuspCount.conjugate

theorem fieldRange_gammaUpperOne :
    IntermediateField.fixedField (CuspCount.group.map (modularFunctionAction 191)).unop =
      (Subgroup.compactifiedQuotientComap (Subgroup.map_mono principal_le_upper :
        (Gamma 191).map sl2zToPSL2R ≤ CuspCount.group.map sl2zToPSL2R)).fieldRange :=
  fixedField_eq principal_le_upper

#print axioms fieldRange_gammaUpperOne
#print axioms toGammaOne

end
end X1191.AnalyticFixedField
