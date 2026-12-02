import DensityMordellLangDeformedSliceAssembly
import DensityMordellLangPolynomialSpecialFibre

/-! # Arithmetic Bézout for arbitrary square finite affine slices -/

namespace GonalityDensity

open MvPolynomial Finset

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ] {r : ℕ}

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "I[" f "]" => Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (f i)))
local notation "A[" f "]" => MvPolynomial σ K₀ ⧸ I[f]

set_option synthInstance.maxHeartbeats 150000 in
/-- Any square family of nonzero original cuts with finite generic affine quotient
gives a bounded eliminant and primitive whole-fibre and residue equations. The
exponent in the residue divisibility and inequalities is the actual local length. -/
theorem squareSlice_projection_bounds
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (hf : ∀ i, f i ≠ 0) (v : σ) (d : σ → ℕ)
    (hd : ∀ i, (parameterFibreEquation (K := K₀) (f i)).totalDegree ≤ d i)
    (h : ℝ) (m : ℕ)
    (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, (f i).support.card ≤ m)
    (W : (Fin (r+1) → ℕ) → ℕ)
    (hW : ∀ i w, (f i).weightedTotalDegree (Sum.elim (0 : σ → ℕ) (w ∘ Fin.succ)) ≤ W w)
    [Module.Finite K₀ A[f]] :
    HasDeformedSliceProjectionBounds f v (∑ i, (d i - 1)) h m W := by
  classical
  apply deformedSlice_projection_bounds f hf v d hd h m hH hm W hW
  intro g _ _ hI
  have : Module.Finite K₀ A[g] := by rw [hI]; infer_instance
  obtain ⟨hreg, E, hEv⟩ :=
    diagonalCut_specialFibre_and_regularity (fun i ↦ parameterFibreEquation (K := K₀) (g i)) d
  exact ⟨hreg, E, hEv v⟩

end GonalityDensity

#print axioms GonalityDensity.squareSlice_projection_bounds
