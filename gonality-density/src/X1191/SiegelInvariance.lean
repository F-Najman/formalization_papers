import X1191.SiegelOrders
import X1191.CuspWidths
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Congruence

/-!
# Invariance of admissible Siegel products on Γ¹(191)

The Kubert–Lang congruence criterion applies on the principal congruence
subgroup. Each coset occurring in Γ¹(191) has a lower unipotent representative,
which fixes all row parameters (k/191,0). Its common eta multiplier cancels
because the exponent sum is divisible by twelve.
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti.ModularForm
open scoped MatrixGroups

namespace X1191.SiegelOrders
open CuspOrders CuspWidths

noncomputable section

private def numerator (k : Idx) : Fin 2 → ℤ := ![(label k : ℤ), 0]

private theorem parameter_eq (k : Idx) :
    parameter k = fun j ↦ ((numerator k j : ℤ) : ℝ) / 191 := by
  ext j
  fin_cases j <;> simp [parameter, numerator]

private theorem product_principal (e : Vector) (s : ℤ) (h : Admissible e s)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma 191) (τ : UpperHalfPlane) :
    product e (γ • τ) = product e τ := by
  simp only [product, parameter_eq]
  apply prod_siegelFunction_div_zpow_smul_of_mem_Gamma (N := 191) Finset.univ numerator e
    (hγ := hγ)
  · simpa [numerator, weight, mul_comm] using h.2
  · simp [numerator]
  · simp [numerator]
  · rw [h.1]
    norm_num

private abbrev lower (t : ℤ) : SL(2,ℤ) :=
  Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t

private theorem product_lower (e : Vector) (s : ℤ) (h : Admissible e s)
    (t : ℤ) (τ : UpperHalfPlane) : product e (lower t • τ) = product e τ := by
  have fixed (k : Idx) :
      parameter k ᵥ* ((lower t : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        parameter k := by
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
theorem product_invariant (e : Vector) (s : ℤ) (h : Admissible e s)
    (γ : SL(2,ℤ)) (hγ : γ ∈ gammaUpperOne 191) (τ : UpperHalfPlane) :
    product e (γ • τ) = product e τ := by
  obtain ⟨ha, hd, hb⟩ := (mem_gammaUpperOne 191 γ).mp hγ
  let u := lower (γ 1 0)
  have hprincipal : u⁻¹ * γ ∈ Gamma 191 := by
    rw [Gamma_mem]
    simp [u, lower, Matrix.SpecialLinearGroup.transvection_inv, Matrix.mul_apply,
      Fin.sum_univ_two, ha, hb, hd]
  calc
    product e (γ • τ) = product e (u • ((u⁻¹ * γ) • τ)) := by simp [mul_smul]
    _ = product e ((u⁻¹ * γ) • τ) := product_lower e s h _ _
    _ = product e τ := product_principal e s h _ hprincipal _

#print axioms product_invariant

end
end X1191.SiegelOrders
