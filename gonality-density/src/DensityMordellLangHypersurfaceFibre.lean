import DensityMordellLangWholeFibreEliminant
import TauCeti.RingTheory.PowerBasis
import Mathlib.RingTheory.AdjoinRoot

/-! # Input-only bounds for a slice with one transverse equation -/

namespace GonalityDensity

open MvPolynomial
open scoped Polynomial

theorem normVariableMap_ne_zero {k : Type*} [Field k] {n : ℕ}
    (P : MvPolynomial (Fin (n+1)) k) (hP : P ≠ 0) :
    normVariableMap (K := FractionRing (MvPolynomial (Fin n) k)) P ≠ 0 := by
  let B := MvPolynomial (Fin n) k
  let K := FractionRing B
  exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective B K)).mpr
    ((map_ne_zero_iff _ (finSuccEquiv k n).injective).mpr hP)

theorem normVariableMap_injective {k : Type*} [Field k] (n : ℕ) :
    Function.Injective (normVariableMap (k := k) (n := n) (K := FractionRing (MvPolynomial (Fin n) k))) :=
  (injective_iff_map_eq_zero _).2 fun p hp ↦ Classical.byContradiction fun hn ↦ normVariableMap_ne_zero p hn hp

theorem adjoinRoot_charpoly_associated {K : Type*} [Field K] (g : K[X]) (hg : g ≠ 0) :
    let A := AdjoinRoot g
    letI : Module.Finite K A := Module.Finite.of_basis (AdjoinRoot.powerBasis hg).basis
    Associated g (Algebra.lsmul K K A (AdjoinRoot.root g)).charpoly := by
  intro A
  let b := AdjoinRoot.powerBasis hg
  let : Module.Finite K A := Module.Finite.of_basis b.basis
  have he : (Algebra.lsmul K K A (AdjoinRoot.root g)).charpoly = g * Polynomial.C g.leadingCoeff⁻¹ := by
    change (Algebra.lmul K A b.gen).charpoly = _
    exact b.charpoly_lmul_gen.trans (AdjoinRoot.minpoly_powerBasis_gen hg)
  rw [he]
  have hu : IsUnit (Polynomial.C g.leadingCoeff⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero ((Polynomial.leadingCoeff_ne_zero).mpr hg))).map Polynomial.C
  exact ⟨hu.unit, by rw [hu.unit_spec]⟩

/-- The input equation itself represents the characteristic polynomial
of the full hypersurface fibre, with its repeated factors. -/
theorem hypersurface_wholeFibre_charpoly {k : Type*} [Field k] {n : ℕ}
    (P : MvPolynomial (Fin (n+1)) k) (hP : P ≠ 0) :
    let K := FractionRing (MvPolynomial (Fin n) k)
    let g := normVariableMap (K := K) P
    let A := AdjoinRoot g
    letI : Module.Finite K A := Module.Finite.of_basis (AdjoinRoot.powerBasis (normVariableMap_ne_zero P hP)).basis
    Associated g (Algebra.lsmul K K A (AdjoinRoot.root g)).charpoly := by
  intro K g A
  exact adjoinRoot_charpoly_associated g (normVariableMap_ne_zero P hP)

/-- A polynomial divisible by the characteristic polynomial bounds the two primitive models
with the local intersection length at any chosen maximal ideal. -/
theorem selected_degree_height_from_charpoly_equation {k : Type*} [Field k] [NumberField k] {n : ℕ}
    (P : MvPolynomial (Fin (n+1)) k) (hP : P ≠ 0)
    (A : Type*) [CommRing A] [Algebra (FractionRing (MvPolynomial (Fin n) k)) A]
    [Module.Finite (FractionRing (MvPolynomial (Fin n) k)) A] (x : A)
    (hχ : (Algebra.lsmul (FractionRing (MvPolynomial (Fin n) k)) _ A x).charpoly ∣
      normVariableMap (K := FractionRing (MvPolynomial (Fin n) k)) P) :
    let K := FractionRing (MvPolynomial (Fin n) k)
    ∀ q : Ideal A, ∀ [q.IsMaximal],
      let e := (Module.length (Localization.AtPrime q) (Localization.AtPrime q)).toNat
      let err := (Module.finrank ℚ k : ℝ) * (2 * ∑ j, P.degreeOf j : ℕ) * Real.log 2
      ∃ F H : MvPolynomial (Fin (n+1)) k,
        ((finSuccEquiv k n) F).IsPrimitive ∧ ((finSuccEquiv k n) H).IsPrimitive ∧
        Associated (normVariableMap (K := K) F) (Algebra.lsmul K K (A ⧸ q) x).charpoly ∧
        Associated (normVariableMap (K := K) H) (Algebra.lsmul K K A x).charpoly ∧
        F ^ e ∣ H ∧ H ∣ P ∧
        (∀ w, H.weightedTotalDegree w ≤ P.weightedTotalDegree w ∧
          e * F.weightedTotalDegree w ≤ P.weightedTotalDegree w) ∧
        H.logHeight ≤ P.logHeight + err ∧ e * F.logHeight ≤ P.logHeight + err := by
  classical
  intro K q hq e err
  let χ := (Algebra.lsmul K K A x).charpoly
  let χr := (Algebra.lsmul K K (A ⧸ q) x).charpoly
  have hf : χr ^ e ∣ χ := residue_charpoly_pow_localLength_dvd K A q x
  obtain ⟨F, H, hpF, hpH, hmF, hmH, hd, _, _⟩ :=
    exists_primitive_models_with_degree_height k K (n := n) χr χ
      (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero e hf
  have hHP : H ∣ P := by
    let E := finSuccEquiv k n
    have hh : E H ∣ E P := hpH.dvd_of_fraction_map_dvd_fraction_map (K := K) (hmH.dvd.trans hχ)
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd E.symm hh
  have hnF : F ≠ 0 := fun h ↦ hpF.ne_zero (by simp [h])
  have hnH : H ≠ 0 := fun h ↦ hpH.ne_zero (by simp [h])
  have hd1 : H ^ 1 ∣ P := by simpa using hHP
  refine ⟨F,H,hpF,hpH,hmF,hmH,hd,hHP,fun w ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using weighted_degree_factor_with_multiplicity w H P 1 hnH hP hd1
  · exact weighted_degree_factor_with_multiplicity w F P e hnF hP (hd.trans hHP)
  · simpa [err] using factor_height_with_multiplicity_le_partial_degrees H P hnH hP hd1
  · exact factor_height_with_multiplicity_le_partial_degrees F P hnF hP (hd.trans hHP)

/-- A hypersurface slice admits primitive models for both the whole
fibre and any of its residue factors. All weighted degree and height
bounds refer directly to the single original equation. The factor
exponent is the length at the chosen maximal ideal of the generic fibre. -/
theorem hypersurface_selected_degree_height_from_equation {k : Type*} [Field k] [NumberField k] {n : ℕ}
    (P : MvPolynomial (Fin (n+1)) k) (hP : P ≠ 0) :
    let B := MvPolynomial (Fin n) k
    let K := FractionRing B
    let g := normVariableMap (K := K) P
    let A := AdjoinRoot g
    letI : Module.Finite K A := Module.Finite.of_basis (AdjoinRoot.powerBasis (normVariableMap_ne_zero P hP)).basis
    ∀ q : Ideal A, ∀ [q.IsMaximal],
      let e := (Module.length (Localization.AtPrime q) (Localization.AtPrime q)).toNat
      let x := AdjoinRoot.root g
      let err := (Module.finrank ℚ k : ℝ) * (2 * ∑ j, P.degreeOf j : ℕ) * Real.log 2
      ∃ F H : MvPolynomial (Fin (n+1)) k,
        ((finSuccEquiv k n) F).IsPrimitive ∧ ((finSuccEquiv k n) H).IsPrimitive ∧
        Associated (normVariableMap (K := K) F) (Algebra.lsmul K K (A ⧸ q) x).charpoly ∧
        Associated (normVariableMap (K := K) H) (Algebra.lsmul K K A x).charpoly ∧
        F ^ e ∣ H ∧ H ∣ P ∧
        (∀ w, H.weightedTotalDegree w ≤ P.weightedTotalDegree w ∧
          e * F.weightedTotalDegree w ≤ P.weightedTotalDegree w) ∧
        H.logHeight ≤ P.logHeight + err ∧ e * F.logHeight ≤ P.logHeight + err := by
  intro B K g A
  let : Module.Finite K A := Module.Finite.of_basis (AdjoinRoot.powerBasis (normVariableMap_ne_zero P hP)).basis
  exact selected_degree_height_from_charpoly_equation P hP A _ (hypersurface_wholeFibre_charpoly P hP).dvd'

end GonalityDensity

#print axioms GonalityDensity.hypersurface_wholeFibre_charpoly
#print axioms GonalityDensity.hypersurface_selected_degree_height_from_equation
