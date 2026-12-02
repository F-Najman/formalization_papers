import DensityMordellLangPowerSliceArithmetic
import DensityMordellLangSquareSliceBezout

/-! # A bounded determinant witness for the balanced power cover -/

namespace GonalityDensity

open MvPolynomial Finset Height
open scoped Polynomial Nat

variable {k σ : Type*} [Field k] [NumberField k] [Fintype σ] {r : ℕ}

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "I[" f "]" => Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (f i)))

/-- The diagonal-deformation cutoff for a square family of balanced pulled cuts. -/
def balancedSliceCutoff (σ : Type*) [Fintype σ] (L : ℕ) : ℕ :=
  Fintype.card σ * (2 * Fintype.card σ * L - 1)

theorem card_add_balancedSliceCutoff (v : σ) (L : ℕ) (hL : 0 < L) :
    Fintype.card σ + balancedSliceCutoff σ L = (2 * Fintype.card σ ^ 2) * L := by
  let n := Fintype.card σ
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hd : 1 ≤ 2 * n * L := Nat.mul_pos (Nat.mul_pos (by decide) hn) hL
  change n + n * (2 * n * L - 1) = 2 * n ^ 2 * L
  calc
    _ = n * ((2 * n * L - 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, add_comm]
    _ = _ := by
      rw [Nat.sub_add_cancel hd, pow_two]
      ac_rfl

/-- Separate parameter degree bounds imply the corresponding weighted budget. -/
def sliceParameterWeight (δ : Fin r → ℕ) (ω : Fin (r+1) → ℕ) : ℕ :=
  ∑ j : Fin r, δ j * ω j.succ

@[simp]
theorem sliceParameterWeight_single_zero (δ : Fin r → ℕ) :
    sliceParameterWeight δ (Pi.single 0 1) = 0 := by
  simp [sliceParameterWeight, Fin.succ_ne_zero]

@[simp]
theorem sliceParameterWeight_single_succ (δ : Fin r → ℕ) (j : Fin r) :
    sliceParameterWeight δ (Pi.single j.succ 1) = δ j := by
  classical
  simp [sliceParameterWeight, Pi.single_apply, Fin.succ_inj, mul_ite, eq_comm]

omit [NumberField k] in
theorem weightedTotalDegree_parameters_le_sliceParameterWeight [DecidableEq σ]
    (p : MvPolynomial (σ ⊕ Fin r) k) (δ : Fin r → ℕ)
    (hδ : ∀ j, p.degreeOf (.inr j) ≤ δ j) (ω : Fin (r+1) → ℕ) :
    p.weightedTotalDegree (Sum.elim (0 : σ → ℕ) (ω ∘ Fin.succ)) ≤ sliceParameterWeight δ ω := by
  classical
  apply Finset.sup_le
  intro b hb
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, smul_zero, sum_const_zero, zero_add]
  apply sum_le_sum
  intro j _
  change b (.inr j) * ω j.succ ≤ δ j * ω j.succ
  exact Nat.mul_le_mul_right _ ((le_degreeOf_of_mem_support (.inr j) hb).trans (hδ j))

omit [Fintype σ] in
private theorem balancedCover_charpoly_eq_of_ideal_eq
    {K : Type*} [Field K] {I J : Ideal (MvPolynomial σ K)}
    [Module.Finite K (MvPolynomial σ K ⧸ I)] [Module.Finite K (MvPolynomial σ K ⧸ J)]
    (h : I = J) (v : σ) :
    (Algebra.lsmul K K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I (X v))).charpoly =
      (Algebra.lsmul K K (MvPolynomial σ K ⧸ J) (Ideal.Quotient.mk J (X v))).charpoly := by
  subst J
  rfl

set_option maxHeartbeats 600000 in
/-- The actual generic power-cover quotient is finite. Its coordinate
characteristic polynomial divides a nonzero eliminant whose determinant
budgets are measured on the original rectangularly bounded cuts. -/
theorem exists_balancedPowerSlice_coverEliminant [DecidableEq σ]
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (v : σ)
    (hf : ∀ i, f i ≠ 0) (w : σ → ℕ) (L : ℕ) (δ : Fin r → ℕ)
    (hw : ∀ j, 0 < w j) (hL : ∀ j, w j ≤ L)
    (hdeg : ∀ i j, (f i).degreeOf (.inl j) ≤ w j)
    (hδ : ∀ i j, (f i).degreeOf (.inr j) ≤ δ j)
    (h : ℝ) (m : ℕ) (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, #(f i).support ≤ m)
    [Module.Finite K₀ (MvPolynomial σ K₀ ⧸ I[f])] :
    let a j := sliceBalancingPower L (w j)
    let J := I[f].map (powerSliceHom (Equiv.refl σ) a).toRingHom
    let B := MvPolynomial σ K₀ ⧸ J
    let N := balancedSliceCutoff σ L
    ∃ hB : Module.Finite K₀ B, letI := hB
      ∃ D : MvPolynomial (Fin (r+1)) k, D ≠ 0 ∧
        (Algebra.lsmul K₀ K₀ B (Ideal.Quotient.mk J (X v))).charpoly ∣ normVariableMap (K := K₀) D ∧
        (∀ ω, D.weightedTotalDegree ω ≤ deformedSliceDegreeBound σ N (sliceParameterWeight δ) ω) ∧
        D.logHeight ≤ deformedSliceInitialHeightBound k σ N h m := by
  classical
  intro a J B N
  let g (i : σ) := powerSliceFibrePullback a (f i)
  have ha (i : σ) : 0 < a i := (sliceBalancingPower_bounds (hw i) (hL i)).1
  have hB : Module.Finite K₀ B := (powerSlice_quotient_finite_finrank (Equiv.refl σ) ha I[f]).1
  have hJ : I[g] = J := powerSliceFibrePullback_cutIdeal a f
  let : Module.Finite K₀ B := hB
  have hBG : Module.Finite K₀ (MvPolynomial σ K₀ ⧸ I[g]) := by
    rw [hJ]
    exact hB
  let : Module.Finite K₀ (MvPolynomial σ K₀ ⧸ I[g]) := hBG
  have hAg (i : σ ⊕ Fin r) : 0 < Sum.elim a (fun _ : Fin r ↦ 1) i := by
    cases i with
    | inl i => exact ha i
    | inr i => exact Nat.one_pos
  have hgn (i : σ) : g i ≠ 0 :=
    (map_ne_zero_iff _ (powerSliceHom_injective (Equiv.refl _) hAg)).mpr (hf i)
  have hG (i : σ) := powerSliceFibrePullback_arithmetic a ha (f i)
  let d : σ → ℕ := fun _ ↦ 2 * Fintype.card σ * L
  have hd (i : σ) : (parameterFibreEquation (K := K₀) (g i)).totalDegree ≤ d i :=
    totalDegree_balancedPowerSliceFibrePullback_le (K := K₀) (f i) w L hw hL (hdeg i)
  have hgH (i : σ) : (g i).logHeight ≤ h := (hG i).2.1.le.trans (hH i)
  have hgm (i : σ) : #(g i).support ≤ m := (hG i).1.le.trans (hm i)
  have hgW (i : σ) (ω : Fin (r+1) → ℕ) :
      (g i).weightedTotalDegree (Sum.elim (0 : σ → ℕ) (ω ∘ Fin.succ)) ≤ sliceParameterWeight δ ω :=
    ((hG i).2.2 (ω ∘ Fin.succ)).le.trans
      (weightedTotalDegree_parameters_le_sliceParameterWeight (f i) δ (hδ i) ω)
  obtain ⟨D,hn,hχ,hdegree,hheight,_⟩ := squareSlice_projection_bounds g hgn v d hd h m hgH hgm
    (sliceParameterWeight δ) hgW
  have hN : ∑ i, (d i - 1) = N := by simp [d, N, balancedSliceCutoff]
  refine ⟨hB, D, hn, ?_, ?_, ?_⟩
  · rw [← balancedCover_charpoly_eq_of_ideal_eq hJ]
    exact hχ
  · simpa only [hN] using hdegree
  · simpa only [hN] using hheight

end GonalityDensity

#print axioms GonalityDensity.card_add_balancedSliceCutoff
#print axioms GonalityDensity.exists_balancedPowerSlice_coverEliminant
