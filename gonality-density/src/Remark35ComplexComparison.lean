import Remark35ComplexTate
import Remark35Complex
import X1191.AnalyticFixedField
import X1191.GeneratorEquiv
import TauCeti.FieldTheory.FunctionField.Gonality.Extension

/-! The complex algebraic and analytic Γ₁ function-field comparison for Remark 3.5. -/

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CongruenceSubgroup
open Matrix Matrix.SpecialLinearGroup MulOpposite UpperHalfPlane
open Subgroup.CompactifiedQuotient
open scoped MatrixGroups Pointwise Manifold IntermediateField

namespace Remark35ComplexComparison
open Theorem12 X1191
open Remark35ComplexTate
noncomputable section

variable (N : ℕ) [NeZero N] [Fact (4 ≤ N)]

private abbrev F := MeromorphicFunction (analyticCurve (Gamma1 N))
private abbrev M := MeromorphicFunction (analyticCurve (Gamma N))
private abbrev label := PrimeMarkedGenerator.label N

private def pullbackToPrincipal : F N →ₐ[ℂ] M N :=
  Subgroup.compactifiedQuotientComap (Subgroup.map_mono (Gamma_le_Gamma1 N))

omit [Fact (4 ≤ N)] in
private theorem exists_fricke :
    ∃ f : F N, pullbackToPrincipal N f = frickeMeromorphicFunction (label N) := by
  apply AlgHom.mem_fieldRange.mp
  change _ ∈ (Subgroup.compactifiedQuotientComap (Subgroup.map_mono (Gamma_le_Gamma1 N) :
    (Gamma N).map sl2zToPSL2R ≤ (Gamma1 N).map sl2zToPSL2R)).fieldRange
  apply (AnalyticFixedField.range_iff (Gamma_le_Gamma1 N) _).mpr
  intro γ hγ
  rw [unop_modularFunctionAction_frickeMeromorphicFunction]
  congr 1
  obtain ⟨_, h11, h10⟩ := (Gamma1_mem N γ).mp hγ
  funext i
  fin_cases i <;>
    simp [label, PrimeMarkedGenerator.label, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10, h11]

private def j : F N :=
  Subgroup.compactifiedQuotientComap ((Gamma1 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R)
    TauCeti.ModularGroup.jMeromorphicFunction

private def fricke : F N := (exists_fricke N).choose

private def periodPair (τ : ℍ) : Fin 2 → ℂ :=
  ![TauCeti.ModularForm.j τ, (12 * (N : ℂ)^2) * frickeFunction (label N) τ]

private def analyticPair : Fin 2 → F N :=
  ![j N, algebraMap ℂ (F N) (12 * (N : ℂ)^2) * fricke N]

private abbrev atQuot (τ : ℍ) : analyticCurve (Gamma1 N) :=
  ofQuotient (Quotient.mk _ τ)

omit [Fact (4 ≤ N)] in
private theorem fricke_eval (τ : ℍ) :
    fricke N (atQuot N τ) = (frickeFunction (label N) τ : OnePoint ℂ) := by
  have he := congrArg (fun f : M N ↦ f (ofQuotient (Quotient.mk _ τ))) (exists_fricke N).choose_spec
  simpa only [fricke, atQuot, pullbackToPrincipal, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk,
    frickeMeromorphicFunction_ofQuotient_mk] using he

omit [Fact (4 ≤ N)] in
private theorem analyticPair_eval (i : Fin 2) (τ : ℍ) :
    analyticPair N i (atQuot N τ) = (periodPair N τ i : OnePoint ℂ) := by
  fin_cases i
  · simp [analyticPair, j, periodPair, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk]
  · simp only [analyticPair, periodPair]
    exact MeromorphicFunction.mul_apply_of_eq_coe
      (congrFun (MeromorphicFunction.coe_algebraMap _) _) (fricke_eval N τ)

omit [Fact (4 ≤ N)] in
private theorem analytic_polynomial_eval (P : MvPolynomial (Fin 2) ℂ) (τ : ℍ) :
    MvPolynomial.aeval (analyticPair N) P (atQuot N τ) =
      (MvPolynomial.aeval (periodPair N τ) P : OnePoint ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C, MeromorphicFunction.coe_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
  | add P Q hp hq =>
    simp only [map_add]
    exact MeromorphicFunction.add_apply_of_eq_coe hp hq
  | mul_X P i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact MeromorphicFunction.mul_apply_of_eq_coe hp (analyticPair_eval N i τ)

omit [Fact (4 ≤ N)] in
private theorem analytic_relation_iff (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval (analyticPair N) P = 0 ↔
      ∀ τ, MvPolynomial.aeval (periodPair N τ) P = 0 := by
  constructor
  · intro h τ
    exact OnePoint.coe_injective ((analytic_polynomial_eval N P τ).symm.trans (by
      rw [h, MeromorphicFunction.coe_zero]))
  · intro h
    apply Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    intro τ
    rw [analytic_polynomial_eval, h, MeromorphicFunction.coe_zero]

private theorem algebraic_at_period (hN : 5 ≤ N) (τ : ℍ) :
    (fun i ↦ atPeriod N τ (universalPair i)) = periodPair N τ := by
  funext i
  change PrimeMarkedTateGenerators.atPeriod N hN τ (universalPair i) = _
  fin_cases i <;> simp [universalPair, periodPair, label]

/-- At every level at least five the function field of the fine complex moduli open embeds into
the meromorphic function field of the compactified quotient, preserving the complex constants. -/
theorem nonempty_gammaOne_embedding (hN : 5 ≤ N) : Nonempty (K N →ₐ[ℂ] F N) := by
  let L := IntermediateField.adjoin ℂ (Set.range (analyticPair N))
  let v : Fin 2 → L := fun i ↦ ⟨analyticPair N i, IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩
  have hv : IntermediateField.adjoin ℂ (Set.range v) = ⊤ := by
    apply IntermediateField.map_injective (f := L.val)
    rw [IntermediateField.adjoin_map, IntermediateField.map_top, IntermediateField.fieldRange_val]
    change IntermediateField.adjoin ℂ (L.val '' Set.range v) = L
    rw [← Set.range_comp]
    rfl
  have hgen : IntermediateField.adjoin ℂ (Set.range (Remark35ComplexTate.pair N)) = ⊤ :=
    generated_of_period_j N (PrimeMarkedTateGenerators.atPeriod_j N hN)
  obtain ⟨e, -⟩ := GeneratorEquiv.exists_algEquiv (Remark35ComplexTate.pair N) v hgen hv (fun P ↦ by
    rw [relation_iff_atPeriod, ← map_eq_zero_iff L.val L.val.injective,
      MvPolynomial.comp_aeval_apply]
    change (∀ τ, MvPolynomial.aeval (fun i ↦ atPeriod N τ (universalPair i)) P = 0) ↔ _
    simp_rw [algebraic_at_period N hN]
    exact (analytic_relation_iff N P).symm)
  exact ⟨L.val.comp e.toAlgHom⟩

open NajmanSupersingular.YOneModel TheoremTwelve GonalitySpecialization

/-- Comparison of the canonical algebraic gonality and the analytic gonality of Γ₁(N). -/
theorem gammaOne_gonality_le_analytic (hN : 5 ≤ N) :
    letI := gammaOneComplex_geometricallyIntegral N (by omega)
    fieldMorphismGonality (gammaOneComplexStructure N) ≤ gonality ℂ (F N) := by
  let c := gammaOneComplexStructure N
  let : GeometricallyIntegral c := gammaOneComplex_geometricallyIntegral N (by omega)
  let : (modularJLineFiber N ℂ (Nat.cast_ne_zero.mpr (NeZero.ne N))).Over (Spec (.of ℂ)) := ⟨c⟩
  let : IsIntegral (modularJLineFiber N ℂ (Nat.cast_ne_zero.mpr (NeZero.ne N))) :=
    GeometricallyIntegral.isIntegral_of_subsingleton c
  let i := (productIso N (Spec (.of ℂ))).inv ≫
    openToModularJLineFiber N ℂ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hi : IsOpenImmersion i := by
    have := openToModularJLineFiber_isOpenImmersion N (by omega) ℂ
      (Nat.cast_ne_zero.mpr (NeZero.ne N))
    dsimp [i]
    infer_instance
  let : i.IsOver (Spec (.of ℂ)) := ⟨by
    change i ≫ c = prod.fst
    dsimp [i, c]
    rw [Category.assoc, openToModularJLineFiber_comp, ← productIso_hom_fst,
      Iso.inv_hom_id_assoc]⟩
  let eCanonical := AlgEquiv.ofRingEquiv (f := i.functionFieldEquiv) (i.functionFieldMap_algebraMap ℂ)
  change gonality ℂ _ ≤ gonality ℂ (F N)
  rw [eCanonical.gonality_eq]
  obtain ⟨e⟩ := nonempty_gammaOne_embedding N hN
  let : CompactSpace (analyticCurve (Gamma1 N)) :=
    (Subgroup.isCofinite_map_sl2zToPSL2R (Gamma1 N)).compactSpace_compactifiedQuotient
  obtain ⟨x, hx, -⟩ := Remark35ComplexTate.isFunctionField N
  have htr : Transcendental ℂ (e x) := fun h ↦ hx ((isAlgebraic_algHom_iff e e.injective).mp h)
  let E := e.fieldRange
  have hle : ℂ⟮e x⟯ ≤ E := IntermediateField.adjoin_le_iff.mpr (by simp [E])
  let : FiniteDimensional ℂ⟮e x⟯ (F N) :=
    MeromorphicFunction.isFunctionField.finiteDimensional_adjoin htr
  let : Algebra ℂ⟮e x⟯ E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let : IsScalarTower ℂ⟮e x⟯ E (F N) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : FiniteDimensional E (F N) := FiniteDimensional.right ℂ⟮e x⟯ E (F N)
  rw [e.equivFieldRange.gonality_eq]
  exact gonality_le_gonality_of_finiteDimensional

/-- Comparison with the degree of every finite holomorphic pencil on the analytic curve. -/
theorem gammaOne_gonality_le_analytic_degree (hN : 5 ≤ N)
    (f : FiniteHolomorphicMap (analyticCurve (Gamma1 N)) (OnePoint ℂ)) :
    letI := gammaOneComplex_geometricallyIntegral N (by omega)
    fieldMorphismGonality (gammaOneComplexStructure N) ≤ degree f := by
  let : CompactSpace (analyticCurve (Gamma1 N)) :=
    (Subgroup.isCofinite_map_sl2zToPSL2R (Gamma1 N)).compactSpace_compactifiedQuotient
  obtain ⟨ht, he⟩ := Remark35Complex.finrank_adjoin_eq_map_degree f
  exact (gammaOne_gonality_le_analytic N hN).trans ((gonality_le_finrank_adjoin ht).trans_eq he)

#print axioms nonempty_gammaOne_embedding
#print axioms gammaOne_gonality_le_analytic_degree

end
end Remark35ComplexComparison
