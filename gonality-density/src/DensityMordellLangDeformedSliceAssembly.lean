import DensityMordellLangDeformedSliceBezout
import DensityMordellLangDeformedSpecialBounds

/-! # Arithmetic Bézout from the original square sliced equations -/

namespace GonalityDensity

open MvPolynomial Finset
open scoped Polynomial

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] {r : ℕ}

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "I[" f "]" => Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (f i)))
local notation "A[" f "]" => MvPolynomial σ K₀ ⧸ I[f]

/-- At the special parameter the affine diagonal deformation is regular and its
special fibre is identified with the original cut algebra, respecting the chosen coordinate. -/
def HasRegularDeformedSliceSpecialization
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (v : σ) (d : σ → ℕ) : Prop :=
  let a (i : σ) := parameterFibreEquation (K := K₀) (f i)
  let g := diagonalDeformation a d
  let Ig := Ideal.span (Set.range g)
  let B := MvPolynomial σ K₀[X] ⧸ Ig
  let J := deformationFibreIdeal K₀ B
  (Function.Injective fun b : B ↦ (Polynomial.X : K₀[X]) • b) ∧
    ∃ E : (B ⧸ J) ≃ₐ[K₀] A[f],
      E (Ideal.Quotient.mk J (Ideal.Quotient.mk Ig (X v))) = Ideal.Quotient.mk I[f] (X v)

private theorem sliceCharpoly_eq_of_ideal_eq {K σ : Type*} [Field K]
    {I J : Ideal (MvPolynomial σ K)}
    [Module.Finite K (MvPolynomial σ K ⧸ I)] [Module.Finite K (MvPolynomial σ K ⧸ J)]
    (h : I = J) (v : σ) :
    (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I (X v))).charpoly =
      (Algebra.lmul K (MvPolynomial σ K ⧸ J) (Ideal.Quotient.mk J (X v))).charpoly := by
  subst J
  rfl

set_option synthInstance.maxHeartbeats 150000 in
/-- The bounded eliminant and primitive whole-fibre and residue equations for the
original affine slice. -/
def HasDeformedSliceProjectionBounds
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (v : σ) (N : ℕ) (h : ℝ) (m : ℕ)
    (W : (Fin (r+1) → ℕ) → ℕ) [Module.Finite K₀ A[f]] : Prop :=
  let x := Ideal.Quotient.mk I[f] (X v)
  ∃ D₀ : MvPolynomial (Fin (r+1)) k, D₀ ≠ 0 ∧
    (Algebra.lsmul K₀ K₀ A[f] x).charpoly ∣ normVariableMap (K := K₀) D₀ ∧
    (∀ w, D₀.weightedTotalDegree w ≤ deformedSliceDegreeBound σ N W w) ∧
    D₀.logHeight ≤ deformedSliceInitialHeightBound k σ N h m ∧
    ∀ q : Ideal A[f], ∀ [q.IsMaximal],
      let e := (Module.length (Localization.AtPrime q) (Localization.AtPrime q)).toNat
      ∃ F H : MvPolynomial (Fin (r+1)) k,
        ((finSuccEquiv k r) F).IsPrimitive ∧ ((finSuccEquiv k r) H).IsPrimitive ∧
        Associated (normVariableMap (K := K₀) F) (Algebra.lsmul K₀ K₀ (A[f] ⧸ q) x).charpoly ∧
        Associated (normVariableMap (K := K₀) H) (Algebra.lsmul K₀ K₀ A[f] x).charpoly ∧
        F ^ e ∣ H ∧ H ∣ D₀ ∧
        (∀ w, H.weightedTotalDegree w ≤ deformedSliceDegreeBound σ N W w ∧
          e * F.weightedTotalDegree w ≤ deformedSliceDegreeBound σ N W w) ∧
        H.logHeight ≤ deformedSliceFactorHeightBound k σ N h m W ∧
        e * F.logHeight ≤ deformedSliceFactorHeightBound k σ N h m W

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assuming regular specialization of the normalized diagonal deformation, the slice
eliminant and its primitive factors satisfy budgets measured on the original cuts.
The residue polynomial occurs with the length of the chosen local fibre ring. -/
theorem deformedSlice_projection_bounds
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (hf : ∀ i, f i ≠ 0) (v : σ) (d : σ → ℕ)
    (hd : ∀ i, (parameterFibreEquation (K := K₀) (f i)).totalDegree ≤ d i)
    (h : ℝ) (m : ℕ)
    (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, (f i).support.card ≤ m)
    (W : (Fin (r+1) → ℕ) → ℕ)
    (hW : ∀ i w, (f i).weightedTotalDegree (Sum.elim (0 : σ → ℕ) (w ∘ Fin.succ)) ≤ W w)
    [Module.Finite K₀ A[f]]
    (hSpecial : ∀ g : σ → MvPolynomial (σ ⊕ Fin r) k,
      (∀ i, ∃ a : (σ ⊕ Fin r) →₀ ℕ, (g i).coeff a = 1) →
      (∀ i, (parameterFibreEquation (K := K₀) (g i)).totalDegree ≤ d i) →
      I[g] = I[f] → HasRegularDeformedSliceSpecialization g v d) :
    HasDeformedSliceProjectionBounds f v (∑ i, (d i - 1)) h m W := by
  classical
  let N := ∑ i, (d i - 1)
  unfold HasDeformedSliceProjectionBounds
  intro x
  obtain ⟨g, hg, hs, hw, hh, hdeg, hI⟩ := exists_normalized_sliceCuts f hf
  have hgdeg (i : σ) : (parameterFibreEquation (K := K₀) (g i)).totalDegree ≤ d i :=
    (hdeg i).trans_le (hd i)
  have hgheight (i : σ) : (g i).logHeight ≤ h := (hh i).trans_le (hH i)
  have hgs (i : σ) : (g i).support.card ≤ m := (congrArg Finset.card (hs i)).trans_le (hm i)
  have hgw (i : σ) (w : Fin (r+1) → ℕ) :
      (g i).weightedTotalDegree (Sum.elim (0 : σ → ℕ) (w ∘ Fin.succ)) ≤ W w :=
    (hw i _).trans_le (hW i w)
  have hFin : Module.Finite K₀ A[g] := by rw [hI]; infer_instance
  obtain ⟨hreg, E, hEv⟩ := hSpecial g hg hgdeg hI
  obtain ⟨D₀, hD₀, hχg, hDW, hDH⟩ :=
    exists_deformed_criticalMinor_special_bounds g v d hgdeg hg h m hgheight hgs W hgw hreg E hEv
  have hχ : (Algebra.lsmul K₀ K₀ A[f] x).charpoly ∣ normVariableMap (K := K₀) D₀ := by
    change (Algebra.lmul K₀ A[f] (Ideal.Quotient.mk I[f] (X v))).charpoly ∣ _
    rw [← sliceCharpoly_eq_of_ideal_eq hI v]
    exact hχg
  refine ⟨D₀, hD₀, hχ, hDW, hDH, ?_⟩
  intro q hq
  exact selected_degree_height_from_deformedSlice_initial A[f] x D₀ hD₀ N h m W hDW hDH hχ q

end GonalityDensity

#print axioms GonalityDensity.deformedSlice_projection_bounds
