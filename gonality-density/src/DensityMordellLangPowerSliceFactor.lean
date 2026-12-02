import DensityMordellLangPowerSliceArithmetic
import DensityMordellLangHypersurfaceFibre
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Order.Ring.Finset

/-! # Primitive equations after raising the retained coordinate to a power -/

namespace GonalityDensity

open MvPolynomial Finset
open scoped Polynomial

variable {k : Type*} [Field k] {r : ℕ}

local notation "R₀" => MvPolynomial (Fin r) k
local notation "K₀" => FractionRing R₀

/-- Leave the parameter exponents unchanged and multiply the retained exponent by `a`. -/
def retainedCoordinateExponents (a : ℕ) (r : ℕ) : Fin (r+1) → ℕ :=
  Fin.cons a (fun (_ : Fin r) ↦ 1)

/-- Multiply only the exponents of the retained variable. -/
noncomputable def retainedCoordinateExpansion (a : ℕ) :
    MvPolynomial (Fin (r+1)) k →ₐ[k] MvPolynomial (Fin (r+1)) k :=
  powerSliceHom (Equiv.refl _) (retainedCoordinateExponents a r)

/-- The norm-variable splitting identifies retained-coordinate substitution with ordinary
univariate expansion. -/
theorem finSuccEquiv_retainedCoordinateExpansion (a : ℕ)
    (H : MvPolynomial (Fin (r+1)) k) :
    finSuccEquiv k r (retainedCoordinateExpansion a H) =
      Polynomial.expand R₀ a (finSuccEquiv k r H) := by
  have h : (finSuccEquiv k r).toAlgHom.comp (retainedCoordinateExpansion a) =
      ((Polynomial.expand R₀ a).restrictScalars k).comp (finSuccEquiv k r).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [retainedCoordinateExpansion, retainedCoordinateExponents, finSuccEquiv_X_zero]
    · simp [retainedCoordinateExpansion, retainedCoordinateExponents, finSuccEquiv_X_succ]
  exact DFunLike.congr_fun h H

theorem normVariableMap_retainedCoordinateExpansion (a : ℕ)
    (H : MvPolynomial (Fin (r+1)) k) :
    normVariableMap (K := K₀) (retainedCoordinateExpansion a H) =
      Polynomial.expand K₀ a (normVariableMap (K := K₀) H) := by
  change (finSuccEquiv k r (retainedCoordinateExpansion a H)).map (algebraMap R₀ K₀) = _
  rw [finSuccEquiv_retainedCoordinateExpansion, Polynomial.map_expand]
  rfl

private theorem isPrimitive_expand {R : Type*} [CommRing R] {p : R[X]}
    (hp : p.IsPrimitive) {a : ℕ} (ha : 0 < a) :
    (Polynomial.expand R a p).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hp ⊢
  intro c hc
  apply hp
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hc ⊢
  intro j
  simpa only [Polynomial.coeff_expand_mul ha] using hc (j * a)

private theorem isPrimitive_pow {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {p : R[X]} (hp : p.IsPrimitive) (n : ℕ) : (p ^ n).IsPrimitive := by
  induction n with
  | zero => simpa only [pow_zero] using Polynomial.isPrimitive_one (R := R)
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- The expanded primitive equation, with the full other-coordinate multiplicity, divides
the cover eliminant when their rational-polynomial images have the corresponding divisibility. -/
theorem retainedCoordinateExpansion_pow_dvd_cover
    (H D : MvPolynomial (Fin (r+1)) k) (p : K₀[X])
    (a m : ℕ) (ha : 0 < a)
    (hH : (finSuccEquiv k r H).IsPrimitive)
    (hRep : Associated (normVariableMap (K := K₀) H) p)
    (hCover : (p.comp ((Polynomial.X : K₀[X]) ^ a)) ^ m ∣ normVariableMap (K := K₀) D) :
    retainedCoordinateExpansion a H ^ m ∣ D := by
  classical
  let _ : NormalizedGCDMonoid R₀ := Classical.arbitrary _
  have hA := (hRep.map (Polynomial.expand K₀ a)).pow_pow (n := m)
  have hd : normVariableMap (K := K₀) (retainedCoordinateExpansion a H ^ m) ∣
      normVariableMap (K := K₀) D := by
    rw [map_pow, normVariableMap_retainedCoordinateExpansion]
    exact hA.dvd.trans hCover
  have hP : (finSuccEquiv k r (retainedCoordinateExpansion a H ^ m)).IsPrimitive := by
    rw [map_pow, finSuccEquiv_retainedCoordinateExpansion]
    exact isPrimitive_pow (isPrimitive_expand hH ha) m
  have hDiv : finSuccEquiv k r (retainedCoordinateExpansion a H ^ m) ∣ finSuccEquiv k r D :=
    hP.dvd_of_fraction_map_dvd_fraction_map (K := K₀) hd
  simpa only [AlgEquiv.symm_apply_apply] using map_dvd (finSuccEquiv k r).symm hDiv

/-- The coordinate-cover multiplicity divides the height and all weighted degree budgets
back to the original primitive equation. Weights on the retained coordinate receive the
additional retained-coordinate exponent. -/
theorem retainedCoordinateExpansion_factor_bounds [NumberField k]
    (H D : MvPolynomial (Fin (r+1)) k) (p : K₀[X])
    (a m : ℕ) (ha : 0 < a) (hD : D ≠ 0)
    (hH : (finSuccEquiv k r H).IsPrimitive)
    (hRep : Associated (normVariableMap (K := K₀) H) p)
    (hCover : (p.comp ((Polynomial.X : K₀[X]) ^ a)) ^ m ∣ normVariableMap (K := K₀) D) :
    (∀ w : Fin (r+1) → ℕ,
      m * H.weightedTotalDegree (fun i ↦ retainedCoordinateExponents a r i * w i) ≤
        D.weightedTotalDegree w) ∧
    (m : ℝ) * H.logHeight ≤ D.logHeight +
      Module.finrank ℚ k * (2 * ∑ j, D.degreeOf j : ℕ) * Real.log 2 := by
  have hd := retainedCoordinateExpansion_pow_dvd_cover H D p a m ha hH hRep hCover
  have hpos : ∀ i : Fin (r+1), 0 < retainedCoordinateExponents a r i := by
    intro i
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · simpa only [retainedCoordinateExponents, Fin.cons_zero] using ha
    · simp [retainedCoordinateExponents]
  have hE₀ : retainedCoordinateExpansion a H ≠ 0 := by
    have hPrim : (finSuccEquiv k r (retainedCoordinateExpansion a H)).IsPrimitive := by
      rw [finSuccEquiv_retainedCoordinateExpansion]
      exact isPrimitive_expand hH ha
    exact fun hz ↦ hPrim.ne_zero (by simp [hz])
  constructor
  · intro w
    have h := weighted_degree_factor_with_multiplicity w (retainedCoordinateExpansion a H) D m hE₀ hD hd
    simpa [retainedCoordinateExpansion, powerSliceHom_weightedTotalDegree (Equiv.refl _) hpos] using h
  · have h := factor_height_with_multiplicity_le_partial_degrees
      (retainedCoordinateExpansion a H) D hE₀ hD hd
    simpa [retainedCoordinateExpansion, powerSliceHom_logHeight (Equiv.refl _) hpos] using h

/-- A singleton weight records the original degree times precisely that coordinate's
expansion exponent. -/
theorem retainedCoordinateExponents_weightedTotalDegree_single
    (H : MvPolynomial (Fin (r+1)) k) (a : ℕ) (j : Fin (r+1)) :
    H.weightedTotalDegree (fun i ↦ retainedCoordinateExponents a r i *
      (Pi.single j (1 : ℕ) : Fin (r+1) → ℕ) i) =
      retainedCoordinateExponents a r j * H.degreeOf j := by
  have hw : (fun i ↦ retainedCoordinateExponents a r i *
      (Pi.single j (1 : ℕ) : Fin (r+1) → ℕ) i) =
      Pi.single j (retainedCoordinateExponents a r j) := by
    funext i
    by_cases h : i = j <;> simp [h]
  rw [hw, weightedTotalDegree, degreeOf_eq_sup, Finset.mul_sup₀]
  simp only [Finsupp.weight_single_index, smul_eq_mul, mul_comm]

/-- In the coefficient variables only the other-coordinate multiplicity appears. In the retained
variable it is multiplied by the retained exponent. -/
theorem retainedCoordinateExpansion_factor_coordinate_bounds [NumberField k]
    (H D : MvPolynomial (Fin (r+1)) k) (p : K₀[X])
    (a m : ℕ) (ha : 0 < a) (hD : D ≠ 0)
    (hH : (finSuccEquiv k r H).IsPrimitive)
    (hRep : Associated (normVariableMap (K := K₀) H) p)
    (hCover : (p.comp ((Polynomial.X : K₀[X]) ^ a)) ^ m ∣ normVariableMap (K := K₀) D) :
    (∀ i : Fin r, m * H.degreeOf i.succ ≤ D.degreeOf i.succ) ∧
    a * m * H.degreeOf 0 ≤ D.degreeOf 0 ∧
    (m : ℝ) * H.logHeight ≤ D.logHeight +
      Module.finrank ℚ k * (2 * ∑ j, D.degreeOf j : ℕ) * Real.log 2 := by
  obtain ⟨hw, hh⟩ :=
    retainedCoordinateExpansion_factor_bounds H D p a m ha hD hH hRep hCover
  refine ⟨fun i ↦ ?_, ?_, hh⟩
  · have h := hw (Pi.single i.succ 1)
    rw [retainedCoordinateExponents_weightedTotalDegree_single, weightedTotalDegree_piSingle] at h
    simpa only [retainedCoordinateExponents, Fin.cons_succ, one_mul] using h
  · have h := hw (Pi.single 0 1)
    rw [retainedCoordinateExponents_weightedTotalDegree_single, weightedTotalDegree_piSingle] at h
    simpa only [retainedCoordinateExponents, Fin.cons_zero, mul_left_comm m a, ← mul_assoc] using h

end GonalityDensity

#print axioms GonalityDensity.finSuccEquiv_retainedCoordinateExpansion
#print axioms GonalityDensity.retainedCoordinateExpansion_pow_dvd_cover
#print axioms GonalityDensity.retainedCoordinateExpansion_factor_bounds
#print axioms GonalityDensity.retainedCoordinateExpansion_factor_coordinate_bounds
