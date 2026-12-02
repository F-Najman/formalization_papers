import DensityMordellLangDeformedNormOrientation
import DensityMordellLangPolynomialDeformationTransfer

/-! # Specializing the arithmetic bounds to the original affine cuts -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial Nat

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] {r : ℕ}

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

set_option maxHeartbeats 600000 in
/-- If the affine deformation is regular in its parameter and its special
fibre is identified with the original cut algebra, the first nonzero
coefficient of the deformed minor is a bounded eliminant for the whole
original fibre, with its scheme-theoretic multiplicities. -/
theorem exists_deformed_criticalMinor_special_bounds
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (v : σ) (e : σ → ℕ)
    (he : ∀ i, (parameterFibreEquation (K := K₀) (f i)).totalDegree ≤ e i)
    (h₁ : ∀ i, ∃ a : (σ ⊕ Fin r) →₀ ℕ, (f i).coeff a = 1)
    (h : ℝ) (m : ℕ)
    (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, #(f i).support ≤ m)
    (W : (Fin (r+1) → ℕ) → ℕ)
    (hW : ∀ i w, (f i).weightedTotalDegree (Sum.elim (0 : σ → ℕ) (w ∘ Fin.succ)) ≤ W w)
    [Module.Finite K₀ (MvPolynomial σ K₀ ⧸ Ideal.span
      (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (f i))))] :
    let a (i : σ) := parameterFibreEquation (K := K₀) (f i)
    let g := diagonalDeformation a e
    let Ig := Ideal.span (Set.range g)
    let B := MvPolynomial σ K₀[X] ⧸ Ig
    let J := deformationFibreIdeal K₀ B
    let Io := Ideal.span (Set.range a)
    let A := MvPolynomial σ K₀ ⧸ Io
    let N := ∑ i, (e i - 1)
    let C₁ := (Fintype.card σ).multichoose (N+1)
    let C₀ := (Fintype.card σ + N).choose N
    (Function.Injective fun b : B ↦ (Polynomial.X : K₀[X]) • b) →
    ∀ E : (B ⧸ J) ≃ₐ[K₀] A,
      E (Ideal.Quotient.mk J (Ideal.Quotient.mk Ig (X v))) = Ideal.Quotient.mk Io (X v) →
      ∃ D₀ : MvPolynomial (Fin (r+1)) k, D₀ ≠ 0 ∧
        (Algebra.lmul K₀ A (Ideal.Quotient.mk Io (X v))).charpoly ∣ normVariableMap (K := K₀) D₀ ∧
        (∀ w, D₀.weightedTotalDegree w ≤ C₁ * W w + C₀ * w 0) ∧
        D₀.logHeight ≤ C₁ * (h + totalWeight k * (Real.log 3 + Real.log (2 * m + 1))) +
          C₀ * totalWeight k * Real.log 2 := by
  classical
  intro a g Ig B J Io A N C₁ C₀ hreg E hEx
  let := deformationParameterAlgebra (k := k) (r := r)
  obtain ⟨hF,s,row,_,_,_,hDdvd,hD₀,hdeg,hheight⟩ :=
    exists_deformed_criticalMinor_initial_bounds f v e he h₁ h m hH hm W hW
  let low := criticalLowMonomials σ N
  let P := projectionColumnEquations (expandedDiagonalCuts f e) v s low
  let D := (macaulayMatrix P row (Sum.elim (fun t : s ↦ t.val.2) (fun j : low ↦ j.val))).det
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
  let : Module.Finite E₀ (MvPolynomial σ E₀ ⧸ Ideal.span (Set.range aE)) := hF
  obtain ⟨hFg, hDdiv⟩ := transport_cut_charpoly_divisibility heq v (normVariableMap (K := E₀) D) hDdvd
  let : Module.Finite E₀ (MvPolynomial σ E₀ ⧸ Ideal.span (Set.range gE)) := hFg
  let : Module.Finite K₀ (B ⧸ J) := Module.Finite.equiv E.symm.toLinearEquiv
  have hEv : deformationParameterMap (k := K₀) ((algebraMap K₀[X] E₀) Polynomial.X) D' =
      normVariableMap (K := E₀) D := deformationNormPolynomial_generic D
  have ⟨_, hspec⟩ := whole_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts
    g v hreg D' hD' (by rw [hEv]; exact hDdiv)
  let z := Ideal.Quotient.mk J (Ideal.Quotient.mk Ig (X v))
  have hOriginal := (charpoly_lmul_dvd_of_surjective E.toAlgHom E.surjective z).trans hspec
  change (Algebra.lmul K₀ A (E z)).charpoly ∣ D'.trailingCoeff at hOriginal
  rw [show E z = Ideal.Quotient.mk Io (X v) from hEx,
    show D'.trailingCoeff = normVariableMap (K := K₀) D₀ from
      deformationNormPolynomial_trailingCoeff D hn] at hOriginal
  exact ⟨D₀, hD₀, hOriginal, hdeg, hheight⟩

end GonalityDensity

#print axioms GonalityDensity.exists_deformed_criticalMinor_special_bounds
