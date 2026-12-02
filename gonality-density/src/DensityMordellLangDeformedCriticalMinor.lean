import DensityMordellLangDiagonalDeformation
import DensityMordellLangCriticalLayerMinor

/-! # A critical-layer Macaulay determinant for the family of original cuts -/

namespace GonalityDensity

open MvPolynomial Finset
open scoped Polynomial

variable {k σ : Type*} [Field k] {r : ℕ}

/-- The original cuts are retained at the zero fibre. The deformation
coordinate is first among the parameters. -/
noncomputable def expandedDiagonalCuts (f : σ → MvPolynomial (σ ⊕ Fin r) k) (e : σ → ℕ)
    (i : σ) : MvPolynomial (σ ⊕ Fin (r+1)) k :=
  (1 - X (.inr 0)) * rename (Sum.map id Fin.succ) (f i) + X (.inr 0) * X (.inl i) ^ e i

/-- Setting the new parameter to zero and keeping the remaining variables. -/
noncomputable def expandedDeformationAtZero :
    MvPolynomial (σ ⊕ Fin (r+1)) k →+* MvPolynomial (σ ⊕ Fin r) k :=
  eval₂Hom C (Sum.elim (fun i ↦ X (.inl i)) (Fin.cases 0 (fun j ↦ X (.inr j))))

@[simp]
theorem expandedDiagonalCuts_atZero (f : σ → MvPolynomial (σ ⊕ Fin r) k) (e : σ → ℕ) (i : σ) :
    expandedDeformationAtZero (expandedDiagonalCuts f e i) = f i := by
  have h (p : MvPolynomial (σ ⊕ Fin r) k) :
      expandedDeformationAtZero (rename (Sum.map id Fin.succ) p) = p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [expandedDeformationAtZero]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => cases i <;> simp [expandedDeformationAtZero] at hp ⊢ <;> simp [hp]
  simp [expandedDiagonalCuts, h, show expandedDeformationAtZero
    (X (.inr 0) : MvPolynomial (σ ⊕ Fin (r+1)) k) = 0 by simp [expandedDeformationAtZero]]

/-- Interpret the deformation coordinate over the original parameter
function field. The first parameter is sent to the new indeterminate. -/
noncomputable def deformationParameterHom :
    MvPolynomial (Fin (r+1)) k →+* FractionRing ((FractionRing (MvPolynomial (Fin r) k))[X]) :=
  (algebraMap (FractionRing (MvPolynomial (Fin r) k))[X] _).comp
    ((Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin r) k) _)).comp
      (finSuccEquiv k r).toRingEquiv.toRingHom)

@[instance_reducible]
noncomputable def deformationParameterAlgebra :
    Algebra (MvPolynomial (Fin (r+1)) k)
      (FractionRing ((FractionRing (MvPolynomial (Fin r) k))[X])) :=
  (deformationParameterHom (k := k) (r := r)).toAlgebra

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "E₀" => FractionRing K₀[X]

private theorem expandedShift_parameterFibreEquation
    (p : MvPolynomial (σ ⊕ Fin r) k) :
    let := deformationParameterAlgebra (k := k) (r := r)
    parameterFibreEquation (K := E₀) (rename (Sum.map id Fin.succ) p) =
      map (algebraMap K₀[X] E₀) (map Polynomial.C (parameterFibreEquation (K := K₀) p)) := by
  let := deformationParameterAlgebra (k := k) (r := r)
  change parameterFibreEquation (K := E₀) _ = _
  have halg : algebraMap (MvPolynomial (Fin (r+1)) k) E₀ =
      deformationParameterHom (r := r) := rfl
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [parameterFibreEquation, halg, deformationParameterHom, finSuccEquiv_apply]
  | add p q hp hq =>
    simpa only [map_add, parameterFibreEquation] using congrArg₂ (· + ·) hp hq
  | mul_X p j hp =>
    cases j <;> simp [parameterFibreEquation, halg, deformationParameterHom,
      finSuccEquiv_X_succ] at hp ⊢ <;> simp [hp]

/-- Passing the expanded family to the parameter function field gives
exactly the one-parameter deformation of the original generic cuts. -/
theorem expandedDiagonalCuts_parameterFibreEquation
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (e : σ → ℕ) (i : σ) :
    let := deformationParameterAlgebra (k := k) (r := r)
    parameterFibreEquation (K := E₀) (expandedDiagonalCuts f e i) =
      map (algebraMap K₀[X] E₀)
        (diagonalDeformation (fun j ↦ parameterFibreEquation (K := K₀) (f j)) e i) := by
  let := deformationParameterAlgebra (k := k) (r := r)
  change parameterFibreEquation (K := E₀) _ = _
  have hh := expandedShift_parameterFibreEquation (f i)
  unfold parameterFibreEquation at hh
  have hzero : (algebraMap (MvPolynomial (Fin (r+1)) k) E₀) (X 0) =
      (algebraMap K₀[X] E₀) Polynomial.X := by
    change deformationParameterHom (X 0) = _
    simp [deformationParameterHom, finSuccEquiv_X_zero]
  simp [expandedDiagonalCuts, diagonalDeformation, parameterFibreEquation, hh, hzero]

/-- The expanded family has a nonzero Macaulay determinant from the
deformed original cuts. Its image contains the whole generic
characteristic polynomial, with the scheme-theoretic multiplicities. -/
theorem exists_deformed_criticalLayer_minor
    [Fintype σ] [DecidableEq σ]
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (v : σ) (e : σ → ℕ)
    (he : ∀ i, (parameterFibreEquation (K := K₀) (f i)).totalDegree ≤ e i) :
    let := deformationParameterAlgebra (k := k) (r := r)
    let N := ∑ i, (e i - 1)
    let F := expandedDiagonalCuts f e
    let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := E₀) (F i)))
    let A := MvPolynomial σ E₀ ⧸ I
    let B := criticalLowMonomials σ N
    ∃ h : Module.Finite E₀ A, letI := h
      ∃ (s : Finset (σ × (σ →₀ ℕ))) (row : (s ⊕ B) ↪ (σ →₀ ℕ)),
        (∀ t ∈ s, t.2.degree + e t.1 = N+1) ∧ s.card = (Fintype.card σ).multichoose (N+1) ∧
        (∀ j, (row j).degree ≤ N+1) ∧
        let P := projectionColumnEquations F v s B
        let D := (macaulayMatrix P row (Sum.elim (fun t : s ↦ t.val.2) (fun j : B ↦ j.val))).det
        D ≠ 0 ∧ (Algebra.lsmul E₀ E₀ A (Ideal.Quotient.mk I (X v))).charpoly ∣
          normVariableMap (K := E₀) D := by
  let := deformationParameterAlgebra (k := k) (r := r)
  dsimp only
  let g i := parameterFibreEquation (K := K₀) (f i)
  have he' : ∀ i, (parameterFibreEquation (K := E₀) (expandedDiagonalCuts f e i)).totalDegree ≤ e i := by
    intro i
    rw [expandedDiagonalCuts_parameterFibreEquation]
    exact degree_diagonalDeformation_generic_le g e he i
  apply exists_criticalLayer_minor (K := E₀) (expandedDiagonalCuts f e) v e _ he'
  intro p hp
  have hh := homogeneous_mem_generic_diagonalDeformation_ideal g e p
    (by simpa only [Nat.add_comm 1] using hp)
  change p ∈ Ideal.span (Set.range (fun i ↦ homogeneousComponent (e i)
    (parameterFibreEquation (K := E₀) (expandedDiagonalCuts f e i))))
  simpa only [expandedDiagonalCuts_parameterFibreEquation, g] using hh

end GonalityDensity

#print axioms GonalityDensity.expandedDiagonalCuts_atZero
#print axioms GonalityDensity.expandedDiagonalCuts_parameterFibreEquation
#print axioms GonalityDensity.exists_deformed_criticalLayer_minor
