import DensityMordellLangBalancedIsolatedCover
import DensityMordellLangPowerSliceRetainedCharpoly
import DensityMordellLangBalancedPrimitiveProjection
import TauCeti.RingTheory.LocalRing.Quotient

/-! # Cancelling the full balanced power degree over an isolated component -/

namespace GonalityDensity

open MvPolynomial Finset Height
open scoped Polynomial TensorProduct Nat

variable {k : Type*} [Field k] [NumberField k] {r s : ℕ}

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "PolyBase" => MvPolynomial (Fin s) (FractionRing (MvPolynomial (Fin r) k))

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Primitive equations at an isolated component satisfy the balanced rectangular
bounds with its actual local intersection length. -/
def HasBalancedIsolatedPrimitiveProjection
    (p : Ideal PolyBase) [p.IsPrime] (I : Ideal PolyBase) (v : Fin s)
    (w : Fin s → ℕ) (L : ℕ) (δ : Fin r → ℕ) (h : ℝ) (M : ℕ) : Prop :=
  let A := localCutQuotient p I
  letI : CommRing A := inferInstanceAs (CommRing (localCutQuotient p I))
  letI : Algebra K₀ A := inferInstanceAs (Algebra K₀ (localCutQuotient p I))
  let z : A := algebraMap PolyBase (localCutQuotient p I) (MvPolynomial.X v)
  ∃ (hA : Module.Finite K₀ A) (hLocal : IsLocalRing A), letI := hA; letI := hLocal
    let ell := (Module.length A A).toNat
    ∃ F H : MvPolynomial (Fin (r+1)) k,
      ((finSuccEquiv k r) F).IsPrimitive ∧ ((finSuccEquiv k r) H).IsPrimitive ∧
      Associated (normVariableMap (K := K₀) F) (Algebra.lsmul K₀ K₀ (IsLocalRing.ResidueField A) z).charpoly ∧
      Associated (normVariableMap (K := K₀) H) (Algebra.lmul K₀ A z).charpoly ∧
      F ^ ell ∣ H ∧ BalancedPrimitiveProjectionBounds v w δ L M h ell F ∧
      BalancedPrimitiveProjectionBounds v w δ L M h 1 H

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 170000 in
set_option backward.isDefEq.respectTransparency false in
/-- The characteristic polynomial of the full cover, followed by cancellation of
the cover degrees, bounds the original primitive equations even when other components
of the special fibre are positive-dimensional. -/
theorem exists_balanced_isolated_primitive_projection
    (f : Fin s → MvPolynomial (Fin s ⊕ Fin r) k) (v : Fin s)
    (w : Fin s → ℕ) (L : ℕ) (δ : Fin r → ℕ)
    (hw : ∀ j, 0 < w j) (hL : ∀ j, w j ≤ L)
    (hdeg : ∀ i j, (f i).degreeOf (.inl j) ≤ w j)
    (hδ : ∀ i j, (f i).degreeOf (.inr j) ≤ δ j)
    (h : ℝ) (hh : 0 ≤ h) (M : ℕ)
    (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, #(f i).support ≤ M)
    (p : Ideal PolyBase) [p.IsMaximal] :
    let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (f i)))
    p ∈ I.minimalPrimes → HasBalancedIsolatedPrimitiveProjection p I v w L δ h M := by
  classical
  intro I hp
  let a := fun j ↦ sliceBalancingPower L (w j)
  have ha (j : Fin s) : 0 < a j := (sliceBalancingPower_bounds (hw j) (hL j)).1
  let A := localCutQuotient p I
  let : CommRing A := inferInstanceAs (CommRing (localCutQuotient p I))
  let : Algebra K₀ A := inferInstanceAs (Algebra K₀ (localCutQuotient p I))
  let : Algebra PolyBase A := inferInstanceAs (Algebra PolyBase (localCutQuotient p I))
  let : IsScalarTower K₀ PolyBase A := inferInstanceAs (IsScalarTower K₀ PolyBase (localCutQuotient p I))
  let hA : Module.Finite K₀ A := finite_isolated_cut_algebra I p hp
  let J := I.map (algebraMap PolyBase (Localization.AtPrime p))
  have hJ : J ≠ ⊤ := by
    have hmJ : J ≤ p.map (algebraMap PolyBase (Localization.AtPrime p)) := Ideal.map_mono hp.le
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal] at hmJ
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hmJ
  let hLoc : IsLocalRing A := TauCeti.isLocalRing_quotient hJ
  let z : A := algebraMap PolyBase A (MvPolynomial.X v)
  let ell := (Module.length A A).toNat
  let χ := (Algebra.lmul K₀ A z).charpoly
  let χr := (Algebra.lsmul K₀ K₀ (IsLocalRing.ResidueField A) z).charpoly
  have heq : χ = χr ^ ell := local_charpoly_eq_residue_pow_length K₀ A A z
  have hD := exists_balanced_isolated_coverEliminant f v w L δ hw hL hdeg hδ h M hH hm p hp
  obtain ⟨D,hn,hcover,hDdeg,hDheight⟩ := hD
  obtain ⟨hV,hχ⟩ := hcover
  have hrel := charpoly_lmul_powerSliceTensor_X (k := K₀) (Equiv.refl (Fin s)) ha A v
  let E := ∏ j ∈ univ.erase v, a j
  have hE : E = ∏ j : {i : Fin s // i ≠ v}, a j := by
    exact Finset.prod_subtype (univ.erase v) (by intro i; simp) a
  have hχH : (χ.comp ((Polynomial.X : K₀[X]) ^ a v)) ^ E ∣ normVariableMap (K := K₀) D := by
    rw [hE, ← hrel]
    exact hχ
  have hχF : (χr.comp ((Polynomial.X : K₀[X]) ^ a v)) ^ (E * ell) ∣ normVariableMap (K := K₀) D := by
    rw [heq, Polynomial.pow_comp, ← pow_mul, mul_comm ell E] at hχH
    exact hχH
  obtain ⟨F,H,hF,hH',hFm,hHm,hFH,_,_⟩ := exists_primitive_models_with_degree_height
    k K₀ (n := r) χr χ (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero
    ell heq.symm.dvd
  have hbF := balanced_bounds_of_primitive_cover_factor v w δ L M h hh hw hL ell
    F D χr hF hFm hn hDdeg hDheight hχF
  have hbH := balanced_bounds_of_primitive_cover_factor v w δ L M h hh hw hL 1
    H D χ hH' hHm hn hDdeg hDheight (by simpa only [mul_one] using hχH)
  exact ⟨hA,hLoc,F,H,hF,hH',hFm,hHm,hFH,hbF,hbH⟩

end GonalityDensity

#print axioms GonalityDensity.exists_balanced_isolated_primitive_projection
