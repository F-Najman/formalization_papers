import X1191.AnalyticFixedField
import TauCeti.NumberTheory.ModularForms.SiegelFunction.ModularUnit

/-! Admissible half-row Siegel products on the compact modular curve Γ¹(p). -/
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti TauCeti.ModularForm
open Subgroup.CompactifiedQuotient
open scoped MatrixGroups

namespace X1191.PrimeProduct
open CuspWidths
noncomputable section

abbrev Idx (p : ℕ) := Fin ((p - 1) / 2)

def parameter (p : ℕ) (i : Idx p) : Fin 2 → ℝ := ![((i.val + 1 : ℕ) : ℝ) / p, 0]

def product (p : ℕ) (e : Idx p → ℤ) (τ : UpperHalfPlane) : ℂ :=
  ∏ i, siegelFunction (parameter p i) τ ^ e i

def Admissible (p : ℕ) (e : Idx p → ℤ) (s : ℤ) : Prop :=
  (∑ i, e i) = 12 * s ∧ (p : ℤ) ∣ ∑ i, ((i.val + 1 : ℕ) : ℤ) ^ 2 * e i

variable {p : ℕ} [Fact p.Prime]

private def numerator (i : Idx p) : Fin 2 → ℤ := ![((i.val + 1 : ℕ) : ℤ), 0]

private theorem parameter_eq (i : Idx p) :
    parameter p i = fun j ↦ (numerator i j : ℝ) / p := by
  ext j
  fin_cases j <;> simp [parameter, numerator]

private theorem unitData (hp : p ≠ 2) (e : Idx p → ℤ) (s : ℤ) (h : Admissible p e s) :
    IsSiegelUnitData p .univ numerator e := by
  have hg := ((Fact.out : p.Prime).odd_of_ne_two hp).coprime_two_left.gcd_eq_one
  constructor
  · intro i _ hi
    have hh := hi 0
    change (p : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) at hh
    have hh' : p ∣ i.val + 1 := by exact_mod_cast hh
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := i.isLt; omega) hh'
  · simpa [numerator, hg, mul_comm] using h.2
  · simp [numerator]
  · simp [numerator]
  · rw [h.1]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

private theorem product_principal (hp : p ≠ 2) (e : Idx p → ℤ) (s : ℤ)
    (h : Admissible p e s) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma p) (τ : UpperHalfPlane) :
    product p e (γ • τ) = product p e τ := by
  have d := unitData hp e s h
  simp only [product, parameter_eq]
  exact prod_siegelFunction_div_zpow_smul_of_mem_Gamma Finset.univ numerator e
    d.dvd_sum_sq₀ d.dvd_sum_sq₁ d.dvd_sum_mul d.twelve_dvd hγ τ

private abbrev lower (t : ℤ) : SL(2,ℤ) :=
  Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t

private theorem product_lower (e : Idx p → ℤ) (s : ℤ) (h : Admissible p e s)
    (t : ℤ) (τ : UpperHalfPlane) : product p e (lower t • τ) = product p e τ := by
  have fixed (k : Idx p) :
      parameter p k ᵥ* ((lower t : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        parameter p k := by
    ext j
    fin_cases j <;> simp [parameter, lower, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  unfold product
  simp_rw [siegelFunction_smul_eq_etaMultiplier_sq_mul, fixed, mul_zpow]
  rw [Finset.prod_mul_distrib, Finset.prod_zpow_eq_zpow_sum_of_isUnit _
    (pow_ne_zero 2 (etaMultiplier_ne_zero (lower t))).isUnit, h.1, _root_.zpow_mul]
  have h12 : (etaMultiplier (lower t) ^ 2) ^ (12 : ℤ) = 1 := by
    simpa only [zpow_ofNat, ← pow_mul] using etaMultiplier_pow_twentyFour (lower t)
  rw [h12, _root_.one_zpow, one_mul]

/-- Forward invariance in Streng's criterion (Theorem 4.1), in the actual Γ¹
convention used for the analytic cusp orders. -/
theorem product_invariant (hp : p ≠ 2) (e : Idx p → ℤ) (s : ℤ) (h : Admissible p e s)
    (γ : SL(2,ℤ)) (hγ : γ ∈ gammaUpperOne p) (τ : UpperHalfPlane) :
    product p e (γ • τ) = product p e τ := by
  obtain ⟨ha, hd, hb⟩ := (mem_gammaUpperOne p γ).mp hγ
  let u := lower (γ 1 0)
  have hprincipal : u⁻¹ * γ ∈ Gamma p := by
    rw [Gamma_mem]
    simp [u, lower, Matrix.SpecialLinearGroup.transvection_inv, Matrix.mul_apply,
      Fin.sum_univ_two, ha, hb, hd]
  calc
    product p e (γ • τ) = product p e (u • ((u⁻¹ * γ) • τ)) := by simp [mul_smul]
    _ = product p e ((u⁻¹ * γ) • τ) := product_lower e s h _ _
    _ = product p e τ := product_principal hp e s h _ hprincipal _

private theorem principal_le : Gamma p ≤ gammaUpperOne p := by
  intro g hg
  obtain ⟨ha,hc,hb,hd⟩ := Gamma_mem.mp hg
  exact (mem_gammaUpperOne _ _).mpr ⟨ha,hd,hc⟩

/-- Each admissible product defines a meromorphic function on the compact curve for Γ¹(p). -/
theorem exists_meromorphic (hp : p ≠ 2) (e : Idx p → ℤ) (s : ℤ) (h : Admissible p e s) :
    ∃ G : AnalyticFixedField.FieldOf (gammaUpperOne p), ∀ τ : UpperHalfPlane,
      G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ) := by
  let F := siegelMeromorphicFunction p Finset.univ numerator e
  have he (τ : UpperHalfPlane) : F (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ) := by
    simpa [F, product, parameter_eq] using
      siegelMeromorphicFunction_ofQuotient_mk (unitData hp e s h) τ
  have hmem := (AnalyticFixedField.range_iff (principal_le (p := p)) F).mpr (by
    intro γ hγ
    apply meromorphicFunction_ext
    intro τ
    rw [modularFunctionAction_apply_ofQuotient, he, he, product_invariant hp e s h γ hγ])
  obtain ⟨G,hG⟩ := AlgHom.mem_fieldRange.mp hmem
  refine ⟨G,fun τ ↦ ?_⟩
  have hv := congrArg (fun f : AnalyticFixedField.FieldOf (Gamma p) ↦
    f (ofQuotient (Quotient.mk _ τ))) hG
  simpa only [Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient,
    TauCeti.Setoid.map_of_le_mk, he] using hv

#print axioms exists_meromorphic
end
end X1191.PrimeProduct
