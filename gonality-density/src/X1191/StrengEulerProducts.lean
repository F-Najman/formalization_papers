module

public import X1191.StrengIntegrality
public import X1191.StrengDenominators
public import TauCeti.RingTheory.PowerSeries.EulerTransform

/-! The reduced formal Siegel product at level 191, in the parameter X = q^(1/191).
The exponents of 1−Xʳ are periodic in r and equal on opposite residues. -/

public noncomputable section
namespace X1191.StrengIntegrality
open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

/-- The multiplicity of an Euler factor of degree r. Multiples of 191 do not occur. -/
def siegelWeight (a : Fin 95 → ℤ) (r : ℕ) : ℤ :=
  if h : 0 < r % 191 ∧ r % 191 ≤ 95 then a ⟨r % 191 - 1, by omega⟩
  else if h' : 95 < r % 191 then a ⟨190 - r % 191, by omega⟩ else 0

@[simp] theorem siegelWeight_small (a : Fin 95 → ℤ) (i : Fin 95) :
    siegelWeight a (i.val+1) = a i := by
  have hi := i.isLt
  simp [siegelWeight, Nat.mod_eq_of_lt (show i.val+1 < 191 by omega), show i.val+1 ≤ 95 by omega]

/-- The coefficientwise product ∏ (1−Xʳ)ᵃʳ, written using the unit (1−X)⁻¹ and X ↦ Xʳ. -/
private def factor (a : Fin 95 → ℤ) (r : ℕ+) : PowerSeries ℤ :=
  expand r r.ne_zero ↑(invOneSubPow ℤ 1 ^ (-siegelWeight a r))

/-- The normalized formal Siegel product with the leading q-power and constant removed.
Only factors of degree at most j contribute to the j-th coefficient. -/
def reducedProduct (a : Fin 95 → ℤ) : PowerSeries ℤ :=
  mk fun j ↦ coeff j (∏ i ∈ range j, factor a i.succPNat)

theorem hasProd_reducedProduct (a : Fin 95 → ℤ) :
    HasProd (fun r : ℕ+ ↦ expand r r.ne_zero
      ↑(invOneSubPow ℤ 1 ^ (-siegelWeight a r))) (reducedProduct a) := by
  let F (n : ℕ) := (range n).map ⟨Nat.succPNat, Nat.succPNat_injective⟩
  have h := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (g := factor a) F (by
    intro n r hr
    have hnr : n+1 ≤ (r : ℕ) := by
      by_contra! hh
      apply hr
      exact mem_map.mpr ⟨(r:ℕ)-1, mem_range.mpr (by have := r.pos; omega), PNat.eq (by simp [Nat.sub_add_cancel r.pos])⟩
    exact (pow_dvd_pow X hnr).trans (X_pow_dvd_expand_invOneSubPow_zpow_sub_one _ r.ne_zero _))
  change HasProd (factor a) (reducedProduct a)
  simpa only [F, reducedProduct, Finset.prod_map, Function.Embedding.coeFn_mk] using h

set_option maxHeartbeats 800000 in
/-- The formal content of Streng, Proposition 4.7 at level 191. Suppose the reduced
q-expansion is rational, has constant coefficient 1 and has a single denominator for
all coefficients. If its nth power is the reduced formal Siegel product with exponents a,
then every aᵢ/n is an integer. -/
theorem integral_exponents_of_reducedProduct (a : Fin 95 → ℤ) {n : ℕ} (hn : 0 < n)
    (f : PowerSeries ℚ) (h1 : constantCoeff f = 1)
    (D : ℕ) (hD : 0 < D) (A : PowerSeries ℤ) (hD' : intSeriesMap A = (D : PowerSeries ℚ)*f)
    (hp : f^n = intSeriesMap (reducedProduct a)) : ∀ i, (n:ℤ) ∣ a i := by
  obtain ⟨c,hc⟩ := integral_of_bounded_of_pow hn _ hp D hD A hD'
  have hc1 : constantCoeff c = 1 := by
    have h := congrArg (constantCoeff (R := ℚ)) hc
    rw [h1] at h
    rw [← coeff_zero_eq_constantCoeff_apply, intSeriesMap, coeff_map, coeff_zero_eq_constantCoeff_apply] at h
    change ((constantCoeff c : ℤ) : ℚ) = 1 at h
    exact_mod_cast h
  have hcn : c^n = reducedProduct a := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    change intSeriesMap (c^n) = intSeriesMap (reducedProduct a)
    rw [map_pow, hc, hp]
  obtain ⟨e,he⟩ := exists_hasProd_expand_invOneSubPow_zpow hc1
  have hep : HasProd (fun r : ℕ+ ↦ expand r r.ne_zero
      ↑(invOneSubPow ℤ 1 ^ ((n:ℤ)*e r))) (reducedProduct a) := by
    rw [← hcn]
    apply (he.pow n).congr_fun
    intro r
    rw [mul_comm (n:ℤ), zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  intro i
  have h := eq_of_hasProd_expand_invOneSubPow_zpow
    (e := fun j ↦ -siegelWeight a j) (e' := fun j ↦ (n:ℤ)*e j)
    (hasProd_reducedProduct a) hep
    (r := i.val+1) (by omega)
  simp only [siegelWeight_small] at h
  exact ⟨-e (i.val+1), by linarith⟩

end X1191.StrengIntegrality
