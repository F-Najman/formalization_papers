import Theorem13aAgreement
import Theorem12GammaOneIndex
import SectionFiveGoodPrimeGeneric

/-! # The minimum density degree of X₁(N) at every prime of good reduction -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry NajmanSupersingular.YOneModel
open TheoremTwelve SectionFive SectionFive.GoodPrime SporadicLifts CongruenceSubgroup

namespace Theorem13
noncomputable section

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finiteness of the degree-d closed points below the supersingular bound. -/
theorem densityBound_all_primes (N p : ℕ) [NeZero N] [Fact p.Prime] (hN : 4 ≤ N)
    (hg : ¬ p ∣ N) : DensityBound (curve N hN ↘ Spec (.of ℚ))
      ((p - 1) * primitiveCount N) (24 * (p + 1)^2) := by
  obtain ⟨hs, hp, hi⟩ := gammaOne_model_good N p hN hg
  let R := DVR p
  let κ := ResidueField R
  let K := AlgebraicClosure κ
  let f := modelStructure p N hg
  let c₀ := Theorem11.primeResidueStructure p f
  let g := Spec.algebraMap κ K
  let _ : CharP κ p := charP_of_injective_ringHom (f := (residueFieldIso p).symm.toRingHom)
    (residueFieldIso p).symm.injective p
  let _ : CharP K p := charP_of_injective_algebraMap (algebraMap κ K).injective p
  have hnκ : (N : κ) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff κ p N)).mpr hg
  let s := residueExtensionBase (R := R) (k := κ)
  let a := (algebraMap κ κ).comp (algebraMap R κ)
  have heq : fieldBase p a = s := by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hOpen : ∃ i : geometricCurve N κ ⟶ pullback s f,
      IsOpenImmersion i ∧ i ≫ pullback.fst s f = structureMap N κ := by
    rw [← heq]
    exact ⟨fieldFibreOpen p N hg a hnκ, fieldFibreOpen_isOpenImmersion p N hg a hN hnκ,
      fieldFibreOpen_comp p N hg a hnκ⟩
  obtain ⟨i, hopen, hover⟩ := hOpen
  have : IsProper c₀ := inferInstanceAs (IsProper (pullback.fst s (modelStructure p N hg)))
  have : SmoothOfRelativeDimension 1 c₀ :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst s (modelStructure p N hg)))
  have : GeometricallyIntegral c₀ :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst s (modelStructure p N hg)))
  obtain ⟨T, τ, hT, hτ, hAgree⟩ := exists_supersingular_agreement p N g c₀ i hover
    (Theorem11.primeResidue_card p) hN hg
  apply (densityBound_curve_iff N p hg hN _ _).mpr
  intro d hd
  by_contra hInf
  have h := Theorem11.theorem11 p 2 f (by decide) T τ hτ hAgree d hInf
  have hsqrt : Real.sqrt (p ^ 2 : ℕ) = (p : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
  rw [hsqrt] at h
  have hm := (div_le_iff₀ (by positivity)).mp h
  have hnat : T.card ≤ (p+1)^2 * d := by
    exact_mod_cast (hm.trans_eq (mul_comm _ _))
  have hcount : 24 * T.card = (p-1) * primitiveCount N := by
    have H := (eq_div_iff (by norm_num : (24 : ℚ) ≠ 0)).mp hT
    rw [← Nat.cast_one, ← Nat.cast_sub (Fact.out : p.Prime).one_le] at H
    exact_mod_cast (mul_comm (24 : ℚ) _).trans H
  rw [← hcount] at hd
  exact (not_lt_of_ge (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 24 hnat)) hd

/-- Theorem 1.3(a). Every degree occurring infinitely often on X₁(N) over ℚ
is at least (p−1)D_N / (12(p+1)²), where D_N is the projective index of Γ₁(N). -/
theorem theorem13a (N p : ℕ) [Fact p.Prime] (hN : 5 ≤ N) (hg : ¬ p ∣ N)
    (d : ℕ) (hinf : (pointsOfDegree (curve N (by omega) ↘ Spec (.of ℚ)) d).Infinite) :
    ((p : ℚ)-1) / (12*((p : ℚ)+1)^2) * Theorem12.modularIndex (Gamma1 N) ≤ (d : ℚ) := by
  let _ : NeZero N := ⟨by omega⟩
  have hd : (p-1) * primitiveCount N ≤ (24*(p+1)^2)*d :=
    le_of_not_gt fun h ↦ hinf (densityBound_all_primes N p (by omega) hg d h)
  have hQ : ((p : ℚ)-1) * primitiveCount N ≤ (24*((p : ℚ)+1)^2) * d := by
    rw [← Nat.cast_one, ← Nat.cast_sub (Fact.out : p.Prime).one_le]
    exact_mod_cast hd
  have hj : (ArithmeticFunction.jordanTotient 2 N : ℚ) = (primitiveCount N : ℚ) := by
    exact_mod_cast (primitiveCount_eq_jordanTotient (n := N) (by omega)).symm
  rw [← gammaOneJordanIndex_eq_modularIndex N (by omega), gammaOneJordanIndex, hj]
  calc
    _ = (((p : ℚ)-1) * primitiveCount N) / (24*((p : ℚ)+1)^2) := by
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm (d : ℚ)] using hQ)

#print axioms densityBound_all_primes
#print axioms theorem13a

end
end Theorem13
