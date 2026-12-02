import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Fricke

/-! The analytic generators of the marked field as rational expressions in the
Tate coefficients at the marked point 1/191. -/

open TauCeti Complex PeriodPair _root_.UpperHalfPlane WeierstrassCurve
open scoped Real

namespace X1191.TateGenerators
noncomputable section

/-- The Tate normal form obtained by uniformizing the elliptic curve with the point 1/191. -/
def tateCurve (τ : ℍ) : WeierstrassCurve ℂ :=
  let ab := (τ.pointedWeierstrassCurve 191).tateNormalFormCoeffs
  WeierstrassCurve.tateNormalForm ab.1 ab.2

private theorem normalized (τ : ℍ) :
    ∃ C : WeierstrassCurve.VariableChange ℂ,
      C • τ.periodPair.weierstrassCurve = tateCurve τ ∧ C.r = ℘[τ.periodPair] (1 / 191) := by
  let X := τ.pointedWeierstrassCurve 191
  have ho : addOrderOf X.point = 191 := τ.addOrderOf_weierstrassPoint_one_div
  have h2 : 2 • X.point ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by omega)
  have h3 : 3 • X.point ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by omega)
  obtain ⟨hb,C,hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm X h2 h3
  have hw : (1 / 191 : ℂ) ∉ τ.periodPair.lattice := by
    intro hm
    have : X.point = 0 := τ.periodPair.weierstrassPoint_of_mem hm
    exact h2 (by rw [this, nsmul_zero])
  change C • (⟨τ.periodPair.weierstrassCurve, τ.periodPair.weierstrassPoint (1/191)⟩ :
    PointedWeierstrassCurve ℂ) = PointedWeierstrassCurve.tateNormalForm X.tateNormalFormCoeffs.1 hb at hC
  rw [τ.periodPair.weierstrassPoint_of_notMem hw, PointedWeierstrassCurve.tateNormalForm_def,
    PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff] at hC
  exact ⟨C,hC.1, by simpa using hC.2.1⟩

/-- The usual j-invariant expressed in the universal Tate curve coefficients. -/
theorem j_eq (τ : ℍ) : TauCeti.ModularForm.j τ = (tateCurve τ).c₄^3 / (tateCurve τ).Δ := by
  obtain ⟨C,hC,_⟩ := normalized τ
  rw [← τ.weierstrassCurve_j_periodPair, WeierstrassCurve.j_eq, ← hC, variableChange_c₄, variableChange_Δ]
  have hu : (↑C.u⁻¹ : ℂ) ≠ 0 := C.u⁻¹.ne_zero
  have hD := τ.periodPair.weierstrassCurve_Δ_ne_zero
  field_simp

private theorem fricke_lattice (τ : ℍ) :
    let W := τ.periodPair.weierstrassCurve
    frickeFunction (![0,1] : Fin 2 → ZMod 191) τ =
      -W.c₄ * W.c₆ * ℘[τ.periodPair] (1 / 191) / (191^2 * W.Δ) := by
  dsimp only
  rw [frickeFunction_def, EisensteinSeries.weightedG2_single_apply, weierstrassCurve_Δ_periodPair]
  simp only [c₄, c₆, b₂, b₄, b₆, PeriodPair.weierstrassCurve_a₁,
    PeriodPair.weierstrassCurve_a₂, PeriodPair.weierstrassCurve_a₃, weierstrassCurve_a₄,
    weierstrassCurve_a₆, g₂_periodPair, g₃_periodPair, Matrix.cons_val_zero,
    Matrix.cons_val_one, ZMod.val_zero, show (1 : ZMod 191).val = 1 from rfl, Nat.cast_zero,
    Nat.cast_one, zero_mul, zero_add]
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hd := _root_.ModularForm.discriminant_ne_zero τ
  rw [mul_pow, Complex.I_sq]
  field_simp
  ring

/-- The Fricke function for the actual row (0,1) in the normalization used by
Tau Ceti, expressed in the Tate normal form at the marked point. -/
theorem fricke_eq (τ : ℍ) : frickeFunction (![0,1] : Fin 2 → ZMod 191) τ =
    -(tateCurve τ).b₂ * (tateCurve τ).c₄ * (tateCurve τ).c₆ /
      (12 * 191^2 * (tateCurve τ).Δ) := by
  obtain ⟨C,hC,hr⟩ := normalized τ
  rw [fricke_lattice, ← hC, variableChange_b₂, variableChange_c₄, variableChange_c₆, variableChange_Δ, hr]
  have hb : τ.periodPair.weierstrassCurve.b₂ = 0 := by simp [b₂]
  rw [hb]
  have hu : (↑C.u⁻¹ : ℂ) ≠ 0 := C.u⁻¹.ne_zero
  have hD := τ.periodPair.weierstrassCurve_Δ_ne_zero
  field_simp
  ring


open _root_.AlgebraicGeometry CategoryTheory WeierstrassCurve.UniversalTate
open TauCeti.AlgebraicGeometry.UniversalTate

/-- Evaluation of the universal Tate coefficient ring at the complex modular
point represented by τ. -/
def atPeriod (τ : ℍ) : ULift.{0} WeierstrassCurve.UniversalTate.Ring →+* ℂ :=
  (Spec.preimage (gamma1QuotientEquivYOnePoints 191 (by decide) ⟦τ⟧ ≫ yOneι 191)).hom

abbrev evaluation := atPeriod

theorem evaluation_curve (τ : ℍ) : curveULift.map (evaluation τ) = tateCurve τ := by
  have h := congrArg Subtype.val (yOnePointsEquiv_gamma1QuotientEquivYOnePoints_mk (N := 191) (by decide) τ)
  change ((evaluation τ) curveULift.a₁, (evaluation τ) curveULift.a₃) =
    (τ.pointedWeierstrassCurve 191).tateNormalFormCoeffs at h
  rw [map_curveULift]
  exact congrArg (fun z : ℂ × ℂ ↦ WeierstrassCurve.tateNormalForm z.1 z.2) h

/-- A regular integral expression on the universal Tate normal form with
discriminant inverted. Dividing by 12·191² gives the Fricke function over ℚ. -/
def frickeNumerator : ULift.{0} WeierstrassCurve.UniversalTate.Ring :=
  -curveULift.b₂ * curveULift.c₄ * curveULift.c₆ * ↑curveULift.Δ'⁻¹

/-- Evaluation of the algebraic modular invariant agrees with analytic j. -/
theorem evaluation_j (τ : ℍ) : evaluation τ curveULift.j = TauCeti.ModularForm.j τ := by
  rw [← WeierstrassCurve.map_j, WeierstrassCurve.j_eq, evaluation_curve, j_eq, div_eq_inv_mul]

/-- The rational universal expression evaluates to the actual Fricke generator
at the analytic modular point. -/
theorem evaluation_fricke (τ : ℍ) :
    evaluation τ frickeNumerator / (12 * 191^2) = frickeFunction (![0,1] : Fin 2 → ZMod 191) τ := by
  rw [frickeNumerator, map_mul, map_mul, map_mul, map_neg, ← WeierstrassCurve.map_b₂,
    ← WeierstrassCurve.map_c₄, ← WeierstrassCurve.map_c₆, ← WeierstrassCurve.coe_inv_map_Δ',
    Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', evaluation_curve, fricke_eq]
  ring

@[simp] theorem atPeriod_j (τ : ℍ) : atPeriod τ curveULift.j = TauCeti.ModularForm.j τ :=
  evaluation_j τ

@[simp] theorem atPeriod_frickeNumerator (τ : ℍ) : atPeriod τ frickeNumerator =
    (12 * 191^2) * frickeFunction (![0,1] : Fin 2 → ZMod 191) τ := by
  have h := (div_eq_iff (by norm_num : (12 * 191^2 : ℂ) ≠ 0)).mp (evaluation_fricke τ)
  exact h.trans (mul_comm _ _)

#print axioms atPeriod_frickeNumerator
#print axioms evaluation_j
#print axioms evaluation_fricke

end
end X1191.TateGenerators
