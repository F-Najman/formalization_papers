import IgusaPrincipalMassAut
import IgusaPrincipalMassLegendreFibres
import IgusaLegendreHasse
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import SectionFiveGeneralDegree

/-! # Supersingular Γ₁ markings at the prime five -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve Polynomial IgusaPrincipalMass NajmanSupersingular
open NajmanSupersingular.YOneModel

namespace SectionFive.Quinary
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {K : Type} [Field K] [CharP K 5] [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem cast_ne_zero (n : ℕ) (h : ¬5 ∣ n) : (n : K) ≠ 0 :=
  (not_congr (CharP.cast_eq_zero_iff K 5 n)).mpr h

omit [IsAlgClosed K] in
/-- In characteristic five, the Deuring polynomial of index two is the quadratic
cutting out the Legendre fibre at j = 0. -/
theorem deuring_at_five (l : K) : (deuringPolynomial K 2).eval l = l*(l-1)+1 := by
  have h5 : (5 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 5
  norm_num [deuringPolynomial, Finset.sum_range_succ, Nat.choose_succ_succ]
  linear_combination l * h5

/-- Every elliptic curve with j = 0 in characteristic five is supersingular. -/
theorem supersingular_of_j_zero (W : WeierstrassCurve K) [W.IsElliptic] (hj : W.j = 0) :
    W.IsSupersingular 5 := by
  have h2 : (2 : K) ≠ 0 := cast_ne_zero 2 (by decide)
  have h3 : (3 : K) ≠ 0 := cast_ne_zero 3 (by decide)
  have hcard := card_legendreFibre_zero h2 h3
  have : Nonempty (LegendreFibre (0 : K)) := Nat.card_pos_iff.mp (by omega) |>.1
  obtain ⟨l⟩ := this
  have := (isElliptic_legendre_iff_ne_zero l.val h2).mpr (legendreFibre_ne_zero_one h2 l)
  have hl := (legendre_j_eq_iff_eval_zero l.val 0 h2).mpr l.property
  obtain ⟨C,hC⟩ := (legendre l.val).exists_variableChange_of_j_eq W (hl.trans hj.symm)
  rw [← hC, isSupersingular_variableChange_iff]
  rw [isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero,
    IgusaLegendreHasse.hasse_eq_binomial l.val (by decide : 5 = 2*2+1) h2]
  apply mul_eq_zero_of_right
  have heval := deuring_at_five l.val
  simp only [deuringPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at heval
  rw [heval]
  have h := l.property
  rw [legendreFibrePolynomial_eval, zero_mul, sub_zero, mul_eq_zero] at h
  have hu : (256 : K) ≠ 0 := cast_ne_zero 256 (by decide)
  exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (h.resolve_left hu)

local instance : DecidableEq K := Classical.decEq _
abbrev model (K : Type) [Field K] := @WeierstrassCurve.ofJ K _ 0 (Classical.decEq K)

theorem model_supersingular : (model K).IsSupersingular 5 :=
  supersingular_of_j_zero _ (ofJ_j 0)

variable (N : ℕ) [NeZero N] (hN : 4 ≤ N) (h5 : ¬ 5 ∣ N)

abbrev agreementPoints (K : Type) [Field K] [CharP K 5] [IsAlgClosed K] :=
  gammaOneClassifiedPoints (model K) (cast_ne_zero N h5) hN

theorem primitiveCount_eq_six_mul_card :
    primitiveCount N = 6 * Nat.card (agreementPoints N hN h5 K) := by
  have h := card_gammaOneClassifiedPoints (model K) (cast_ne_zero N h5) hN
  rw [card_autGroup_of_j_zero (cast_ne_zero 2 (by decide)) (cast_ne_zero 3 (by decide))
    _ (ofJ_j 0), ← primitiveCount_eq_jordanTotient (n := N) (by omega)] at h
  change (Nat.card (agreementPoints N hN h5 K) : ℚ) = _ at h
  push_cast at h
  exact_mod_cast (show (primitiveCount N : ℚ) = 6 * Nat.card (agreementPoints N hN h5 K) by linarith)

instance : Finite (agreementPoints N hN h5 K) := by
  apply Nat.finite_of_card_ne_zero
  have h := primitiveCount_eq_six_mul_card (K := K) N hN h5
  have hp := primitiveCount_pos (n := N) (by omega)
  omega

include hN h5 in
/-- The characteristic-five geometric gonality bound for the integral fine modular curve. -/
theorem gonality_bound [IsIntegral (geometricCurve N K)] :
    primitiveCount N ≤ 156 * gonality K (geometricCurve N K).functionField := by
  let g : baseField K ⟶ baseField (ZMod 5) :=
    Spec.map (CommRingCat.ofHom (ZMod.castHom (dvd_refl 5) K))
  have hc : Nat.card (ZMod 5) = 5^1 := by rw [Nat.card_eq_fintype_card, ZMod.card, pow_one]
  have : Finite (gammaOneClassifiedPoints (model K) (cast_ne_zero N h5) hN) :=
    inferInstanceAs (Finite (agreementPoints N hN h5 K))
  have h := card_gammaOneClassifiedPoints_le_mul_gonality 5 g hc (model K)
    model_supersingular (cast_ne_zero N h5) hN (Nat.prime_five.coprime_iff_not_dvd.mpr h5)
  change Nat.card (agreementPoints N hN h5 K) ≤ (5^2+1)*_ at h
  rw [primitiveCount_eq_six_mul_card (K := K) N hN h5]
  omega

#print axioms supersingular_of_j_zero
#print axioms primitiveCount_eq_six_mul_card
#print axioms gonality_bound

end
end SectionFive.Quinary
