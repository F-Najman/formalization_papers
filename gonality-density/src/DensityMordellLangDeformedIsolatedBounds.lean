import DensityMordellLangDeformedNormOrientation
import DensityMordellLangIsolatedPolynomialTransfer
import DensityMordellLangSliceCutNormalization
import TauCeti.RingTheory.LocalRing.Quotient

/-! # Isolated specialization of the arithmetic Bézout bounds -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial Nat

variable {k : Type*} [Field k] [NumberField k] {r s : ℕ}

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "E₀" => FractionRing K₀[X]

private theorem transport_cut_charpoly_divisibility {E σ ι : Type*} [Field E]
    {g g' : ι → MvPolynomial σ E} (h : g = g') (v : σ) (D : E[X])
    [Module.Finite E (MvPolynomial σ E ⧸ Ideal.span (Set.range g))]
    (hd : (Algebra.lsmul E E (MvPolynomial σ E ⧸ Ideal.span (Set.range g))
      (Ideal.Quotient.mk (Ideal.span (Set.range g)) (X v))).charpoly ∣ D) :
    ∃ hF : Module.Finite E (MvPolynomial σ E ⧸ Ideal.span (Set.range g')), letI := hF
      (Algebra.lsmul E E (MvPolynomial σ E ⧸ Ideal.span (Set.range g'))
        (Ideal.Quotient.mk (Ideal.span (Set.range g')) (X v))).charpoly ∣ D := by
  subst g'
  exact ⟨inferInstance, hd⟩

/-- The cut algebra localized at the chosen ambient point. -/
abbrev localCutQuotient {P : Type*} [CommRing P] (p I : Ideal P) [p.IsPrime] :=
  Localization.AtPrime p ⧸ I.map (algebraMap P (Localization.AtPrime p))

private def HasLocalCutCharpolyFactor {K : Type*} [Field K] {s : ℕ}
    (p : Ideal (MvPolynomial (Fin s) K)) [p.IsPrime]
    (J : Ideal (MvPolynomial (Fin s) K)) (v : Fin s) (D : Polynomial K) : Prop :=
  let B := localCutQuotient p J
  letI : CommRing B := inferInstanceAs (CommRing (localCutQuotient p J))
  letI : Algebra K B := inferInstanceAs (Algebra K (localCutQuotient p J))
  let z : B := Ideal.Quotient.mk (J.map (algebraMap (MvPolynomial (Fin s) K) (Localization.AtPrime p)))
    (algebraMap (MvPolynomial (Fin s) K) (Localization.AtPrime p) (MvPolynomial.X v))
  ∃ hFin : Module.Finite K B, letI := hFin
    (Algebra.lmul K B z).charpoly ∣ D

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- Arithmetic bounds for an eliminant of the whole local cut algebra. -/
def HasDeformedIsolatedBounds
    (p : Ideal (MvPolynomial (Fin s) K₀)) [p.IsPrime]
    (Io : Ideal (MvPolynomial (Fin s) K₀)) (v : Fin s) (N : ℕ)
    (h : ℝ) (m : ℕ) (W : (Fin (r+1) → ℕ) → ℕ) : Prop :=
    let J := Io.map (algebraMap (MvPolynomial (Fin s) K₀) (Localization.AtPrime p))
    let B := localCutQuotient p Io
    letI : CommRing B := inferInstanceAs (CommRing (localCutQuotient p Io))
    letI : Algebra K₀ B := inferInstanceAs (Algebra K₀ (localCutQuotient p Io))
    let z : B := Ideal.Quotient.mk J
      (algebraMap (MvPolynomial (Fin s) K₀) (Localization.AtPrime p) (MvPolynomial.X v))
    let C₁ := s.multichoose (N+1)
    let C₀ := (s + N).choose N
    ∃ (hFin : Module.Finite K₀ B) (hLocal : IsLocalRing B), letI := hFin; letI := hLocal
      ∃ D₀ : MvPolynomial (Fin (r+1)) k, D₀ ≠ 0 ∧
        (Algebra.lmul K₀ B z).charpoly ∣ normVariableMap (K := K₀) D₀ ∧
        (Algebra.lsmul K₀ K₀ (IsLocalRing.ResidueField B) z).charpoly ^
          (Module.length B B).toNat ∣ (Algebra.lmul K₀ B z).charpoly ∧
        (∀ w, D₀.weightedTotalDegree w ≤ C₁ * W w + C₀ * w 0) ∧
        D₀.logHeight ≤ C₁ * (h + totalWeight k * (Real.log 3 + Real.log (2 * m + 1))) +
          C₀ * totalWeight k * Real.log 2

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first nonzero coefficient of the diagonally deformed critical minor is a bounded
eliminant for the entire local intersection algebra at an isolated closed point. -/
theorem exists_deformed_criticalMinor_isolated_special_bounds_normalized
    (f : Fin s → MvPolynomial (Fin s ⊕ Fin r) k) (v : Fin s) (e : Fin s → ℕ)
    (he : ∀ i, (parameterFibreEquation (K := K₀) (f i)).totalDegree ≤ e i)
    (h₁ : ∀ i, ∃ a : (Fin s ⊕ Fin r) →₀ ℕ, (f i).coeff a = 1)
    (h : ℝ) (m : ℕ)
    (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, #(f i).support ≤ m)
    (W : (Fin (r+1) → ℕ) → ℕ)
    (hW : ∀ i w, (f i).weightedTotalDegree (Sum.elim (0 : Fin s → ℕ) (w ∘ Fin.succ)) ≤ W w)
    (p : Ideal (MvPolynomial (Fin s) K₀)) [p.IsMaximal] :
    let a (i : Fin s) := parameterFibreEquation (K := K₀) (f i)
    let Io := Ideal.span (Set.range a)
    p ∈ Io.minimalPrimes → HasDeformedIsolatedBounds p Io v (∑ i, (e i - 1)) h m W := by
  classical
  intro a Io hp
  let N := ∑ i, (e i - 1)
  unfold HasDeformedIsolatedBounds
  intro J B z C₁ C₀
  let g := diagonalDeformation a e
  let := deformationParameterAlgebra (k := k) (r := r)
  obtain ⟨hF,scuts,row,_,_,_,hDdvd,hD₀,hdeg,hheight⟩ :=
    exists_deformed_criticalMinor_initial_bounds f v e he h₁ h m hH hm W hW
  let low := criticalLowMonomials (Fin s) N
  let P := projectionColumnEquations (expandedDiagonalCuts f e) v scuts low
  let D := (macaulayMatrix P row (Sum.elim (fun t : scuts ↦ t.val.2) (fun j : low ↦ j.val))).det
  let T := deformationPolynomial D
  let D₀ := T.coeff T.natTrailingDegree
  have hD₀n : D₀ ≠ 0 := hD₀
  have hn : D ≠ 0 := by
    intro hz
    have hT : T = 0 := by
      change deformationPolynomial D = 0
      rw [hz]
      simp [deformationPolynomial]
    apply hD₀n
    change T.coeff T.natTrailingDegree = 0
    rw [hT, Polynomial.coeff_zero]
  let D' := deformationNormPolynomial D
  have hD' : D' ≠ 0 := by
    intro hz
    have hh := deformationNormPolynomial_trailingCoeff D hn
    change D'.trailingCoeff = normVariableMap (K := K₀) D₀ at hh
    rw [hz, Polynomial.trailingCoeff_zero] at hh
    have hψ : Function.Injective (normVariableMap (k := k) (K := K₀) (n := r)) :=
      (Polynomial.map_injective _ (IsFractionRing.injective _ K₀)).comp (finSuccEquiv k r).injective
    exact hD₀ (hψ (hh.symm.trans (map_zero _).symm))
  let aE i := parameterFibreEquation (K := E₀) (expandedDiagonalCuts f e i)
  let gE i := map (algebraMap K₀[X] E₀) (g i)
  have heq : aE = gE := funext (expandedDiagonalCuts_parameterFibreEquation f e)
  let : Module.Finite E₀ (MvPolynomial (Fin s) E₀ ⧸ Ideal.span (Set.range aE)) := hF
  obtain ⟨hFg, hDdiv⟩ := transport_cut_charpoly_divisibility heq v (normVariableMap (K := E₀) D) hDdvd
  let : Module.Finite E₀ (MvPolynomial (Fin s) E₀ ⧸ Ideal.span (Set.range gE)) := hFg
  have hEv : deformationParameterMap (k := K₀) ((algebraMap K₀[X] E₀) Polynomial.X) D' =
      normVariableMap (K := E₀) D := deformationNormPolynomial_generic D
  have ha₀ : (fun i ↦ MvPolynomial.map (Polynomial.evalRingHom (0 : K₀)) (g i)) = a :=
    funext (diagonalDeformation_eval_zero a e)
  have hp' : p ∈ (Ideal.span (Set.range (fun i ↦
      MvPolynomial.map (Polynomial.evalRingHom (0 : K₀)) (g i)))).minimalPrimes := by
    rwa [ha₀]
  have hlocal := isolated_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts
    g v p hp' D' hD' (by rw [hEv]; exact hDdiv)
  have hfac : HasLocalCutCharpolyFactor p
      (Ideal.span (Set.range (fun i ↦ MvPolynomial.map (Polynomial.evalRingHom (0 : K₀)) (g i))))
      v D'.trailingCoeff := hlocal.2
  rw [ha₀] at hfac
  obtain ⟨hFin, hχ⟩ := hfac
  change Module.Finite K₀ B at hFin
  let : Module.Finite K₀ B := hFin
  have hJ : J ≠ ⊤ := by
    have hmJ : J ≤ p.map (algebraMap (MvPolynomial (Fin s) K₀) (Localization.AtPrime p)) :=
      Ideal.map_mono hp.le
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal] at hmJ
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hmJ
  let hLocal : IsLocalRing B := TauCeti.isLocalRing_quotient hJ
  change (Algebra.lmul K₀ B z).charpoly ∣ D'.trailingCoeff at hχ
  rw [show D'.trailingCoeff = normVariableMap (K := K₀) D₀ from
    deformationNormPolynomial_trailingCoeff D hn] at hχ
  have hres :
      (Algebra.lsmul K₀ K₀ (IsLocalRing.ResidueField B) z).charpoly ^
        (Module.length B B).toNat ∣ (Algebra.lmul K₀ B z).charpoly :=
    (local_charpoly_eq_residue_pow_length K₀ B B z).symm.dvd
  exact ⟨hFin, hLocal, D₀, hD₀, hχ, hres, by simpa using hdeg, by simpa using hheight⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- At every isolated closed point of a square cut system, the original nonzero cuts
give a bounded eliminant for the whole local intersection algebra. -/
theorem exists_deformed_criticalMinor_isolated_special_bounds
    (f : Fin s → MvPolynomial (Fin s ⊕ Fin r) k) (v : Fin s) (e : Fin s → ℕ)
    (he : ∀ i, (parameterFibreEquation (K := K₀) (f i)).totalDegree ≤ e i)
    (hf : ∀ i, f i ≠ 0)
    (h : ℝ) (m : ℕ)
    (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, #(f i).support ≤ m)
    (W : (Fin (r+1) → ℕ) → ℕ)
    (hW : ∀ i w, (f i).weightedTotalDegree (Sum.elim (0 : Fin s → ℕ) (w ∘ Fin.succ)) ≤ W w)
    (p : Ideal (MvPolynomial (Fin s) K₀)) [p.IsMaximal] :
    let a (i : Fin s) := parameterFibreEquation (K := K₀) (f i)
    let Io := Ideal.span (Set.range a)
    p ∈ Io.minimalPrimes → HasDeformedIsolatedBounds p Io v (∑ i, (e i - 1)) h m W := by
  classical
  intro a Io hp
  obtain ⟨g, hg, hs, hw, hh, hdeg, hI⟩ := exists_normalized_sliceCuts f hf
  have hgdeg (i : Fin s) : (parameterFibreEquation (K := K₀) (g i)).totalDegree ≤ e i :=
    (hdeg i).trans_le (he i)
  have hgheight (i : Fin s) : (g i).logHeight ≤ h := (hh i).trans_le (hH i)
  have hgs (i : Fin s) : (g i).support.card ≤ m := (congrArg Finset.card (hs i)).trans_le (hm i)
  have hgw (i : Fin s) (w : Fin (r+1) → ℕ) :
      (g i).weightedTotalDegree (Sum.elim (0 : Fin s → ℕ) (w ∘ Fin.succ)) ≤ W w :=
    (hw i _).trans_le (hW i w)
  have hpg : p ∈ (Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (g i)))).minimalPrimes := by
    rwa [hI]
  have h := exists_deformed_criticalMinor_isolated_special_bounds_normalized
    g v e hgdeg hg h m hgheight hgs W hgw p hpg
  simpa only [hI] using h

end GonalityDensity

#print axioms GonalityDensity.exists_deformed_criticalMinor_isolated_special_bounds_normalized

#print axioms GonalityDensity.exists_deformed_criticalMinor_isolated_special_bounds
