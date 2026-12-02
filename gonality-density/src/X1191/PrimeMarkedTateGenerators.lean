import X1191.TateGenerators
import X1191.PrimeMarkedGenerator

/-! The analytic generators of the marked field as rational expressions in the
Tate coefficients at the marked point 1/p. -/

open TauCeti Complex PeriodPair _root_.UpperHalfPlane WeierstrassCurve
open scoped Real

namespace X1191.PrimeMarkedTateGenerators
noncomputable section

variable (p : ℕ) [NeZero p]

/-- The Tate normal form obtained by uniformizing the elliptic curve with the point 1/p. -/
def tateCurve (τ : ℍ) : WeierstrassCurve ℂ :=
  let ab := (τ.pointedWeierstrassCurve p).tateNormalFormCoeffs
  WeierstrassCurve.tateNormalForm ab.1 ab.2

private theorem normalized (hp : 5 ≤ p) (τ : ℍ) :
    ∃ C : WeierstrassCurve.VariableChange ℂ,
      C • τ.periodPair.weierstrassCurve = tateCurve p τ ∧ C.r = ℘[τ.periodPair] (1 / (p : ℂ)) := by
  let X := τ.pointedWeierstrassCurve p
  have ho : addOrderOf X.point = p := τ.addOrderOf_weierstrassPoint_one_div (N := p)
  have h2 : 2 • X.point ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by omega)
  have h3 : 3 • X.point ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by omega)
  obtain ⟨hb,C,hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm X h2 h3
  have hw : (1 / p : ℂ) ∉ τ.periodPair.lattice := by
    intro hm
    have : X.point = 0 := τ.periodPair.weierstrassPoint_of_mem hm
    exact h2 (by rw [this, nsmul_zero])
  change C • (⟨τ.periodPair.weierstrassCurve, τ.periodPair.weierstrassPoint (1/p)⟩ :
    PointedWeierstrassCurve ℂ) = PointedWeierstrassCurve.tateNormalForm X.tateNormalFormCoeffs.1 hb at hC
  rw [τ.periodPair.weierstrassPoint_of_notMem hw, PointedWeierstrassCurve.tateNormalForm_def,
    PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff] at hC
  exact ⟨C,hC.1, by simpa using hC.2.1⟩

/-- The usual j-invariant expressed in the universal Tate curve coefficients. -/
theorem j_eq (hp : 5 ≤ p) (τ : ℍ) : TauCeti.ModularForm.j τ = (tateCurve p τ).c₄^3 / (tateCurve p τ).Δ := by
  obtain ⟨C,hC,_⟩ := normalized p hp τ
  rw [← τ.weierstrassCurve_j_periodPair, WeierstrassCurve.j_eq, ← hC, variableChange_c₄, variableChange_Δ]
  have hu : (↑C.u⁻¹ : ℂ) ≠ 0 := C.u⁻¹.ne_zero
  have hD := τ.periodPair.weierstrassCurve_Δ_ne_zero
  field_simp

private theorem fricke_lattice (hp : 5 ≤ p) (τ : ℍ) :
    let W := τ.periodPair.weierstrassCurve
    frickeFunction (PrimeMarkedGenerator.label p) τ =
      -W.c₄ * W.c₆ * ℘[τ.periodPair] (1 / p) / ((p : ℂ)^2 * W.Δ) := by
  dsimp only
  rw [frickeFunction_def, EisensteinSeries.weightedG2_single_apply, weierstrassCurve_Δ_periodPair]
  simp only [c₄, c₆, b₂, b₄, b₆, PeriodPair.weierstrassCurve_a₁,
    PeriodPair.weierstrassCurve_a₂, PeriodPair.weierstrassCurve_a₃, weierstrassCurve_a₄,
    weierstrassCurve_a₆, g₂_periodPair, g₃_periodPair, PrimeMarkedGenerator.label, Matrix.cons_val_zero,
    Matrix.cons_val_one, ZMod.val_zero, ZMod.val_one'' (by omega : p ≠ 1), Nat.cast_zero,
    Nat.cast_one, zero_mul, zero_add]
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hd := _root_.ModularForm.discriminant_ne_zero τ
  rw [mul_pow, Complex.I_sq]
  field_simp
  ring

/-- The Fricke function for the actual row (0,1) in the normalization used by
Tau Ceti, expressed in the Tate normal form at the marked point. -/
theorem fricke_eq (hp : 5 ≤ p) (τ : ℍ) : frickeFunction (PrimeMarkedGenerator.label p) τ =
    -(tateCurve p τ).b₂ * (tateCurve p τ).c₄ * (tateCurve p τ).c₆ /
      (12 * (p : ℂ)^2 * (tateCurve p τ).Δ) := by
  obtain ⟨C,hC,hr⟩ := normalized p hp τ
  rw [fricke_lattice p hp, ← hC, variableChange_b₂, variableChange_c₄, variableChange_c₆, variableChange_Δ, hr]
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
def atPeriod (hp : 5 ≤ p) (τ : ℍ) : ULift.{0} WeierstrassCurve.UniversalTate.Ring →+* ℂ :=
  (Spec.preimage (gamma1QuotientEquivYOnePoints p (by omega) ⟦τ⟧ ≫ yOneι p)).hom

abbrev evaluation (hp : 5 ≤ p) := atPeriod p hp

omit [NeZero p] in
theorem evaluation_curve (hp : 5 ≤ p) (τ : ℍ) : curveULift.map (evaluation p hp τ) = tateCurve p τ := by
  have h := congrArg Subtype.val (yOnePointsEquiv_gamma1QuotientEquivYOnePoints_mk (N := p) (by omega) τ)
  change ((evaluation p hp τ) curveULift.a₁, (evaluation p hp τ) curveULift.a₃) =
    (τ.pointedWeierstrassCurve p).tateNormalFormCoeffs at h
  rw [map_curveULift]
  exact congrArg (fun z : ℂ × ℂ ↦ WeierstrassCurve.tateNormalForm z.1 z.2) h

abbrev frickeNumerator := TateGenerators.frickeNumerator

/-- Evaluation of the algebraic modular invariant agrees with analytic j. -/
theorem evaluation_j (hp : 5 ≤ p) (τ : ℍ) : evaluation p hp τ curveULift.j = TauCeti.ModularForm.j τ := by
  rw [← WeierstrassCurve.map_j, WeierstrassCurve.j_eq, evaluation_curve, j_eq p hp, div_eq_inv_mul]

/-- The rational universal expression evaluates to the actual Fricke generator
at the analytic modular point. -/
theorem evaluation_fricke (hp : 5 ≤ p) (τ : ℍ) :
    evaluation p hp τ frickeNumerator / (12 * (p : ℂ)^2) = frickeFunction (PrimeMarkedGenerator.label p) τ := by
  unfold frickeNumerator TateGenerators.frickeNumerator
  rw [map_mul, map_mul, map_mul, map_neg, ← WeierstrassCurve.map_b₂,
    ← WeierstrassCurve.map_c₄, ← WeierstrassCurve.map_c₆, ← WeierstrassCurve.coe_inv_map_Δ',
    Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', evaluation_curve, fricke_eq p hp]
  ring

@[simp] theorem atPeriod_j (hp : 5 ≤ p) (τ : ℍ) : atPeriod p hp τ curveULift.j = TauCeti.ModularForm.j τ :=
  evaluation_j p hp τ

@[simp] theorem atPeriod_frickeNumerator (hp : 5 ≤ p) (τ : ℍ) : atPeriod p hp τ frickeNumerator =
    (12 * (p : ℂ)^2) * frickeFunction (PrimeMarkedGenerator.label p) τ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp0))).mp
    (evaluation_fricke p hp τ)
  exact h.trans (mul_comm _ _)

#print axioms atPeriod_frickeNumerator
#print axioms evaluation_j
#print axioms evaluation_fricke

end
end X1191.PrimeMarkedTateGenerators
