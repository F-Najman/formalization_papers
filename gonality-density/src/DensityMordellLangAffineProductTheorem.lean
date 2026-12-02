import DensityMordellLangIntrinsicDerivativeOneBlockProjection
import DensityMordellLangUniformBlockCutBounds
import DensityMordellLangBlockWeightSeparation

/-! # The pointwise affine product bound for separated block weights -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues TopologicalSpace
open scoped ENNReal Polynomial Nat

universe u

variable {k τ : Type*} [Field k] [NumberField k] [Fintype τ]

/-- At least one block of the extension-field point satisfies an equation
with bounded positive degree and bounded weighted logarithmic height. -/
def HasAffineProductBlockEquation {E : Type u} [Field E] [Algebra k E] {m : ℕ}
    (b : τ → Fin m) (w : Fin m → ℕ) (P : MvPolynomial τ k) (L : ℕ)
    (A : ℝ) (y : τ → E) : Prop :=
  ∃ j : Fin m, ∃ Q : MvPolynomial {i // b i = j} k,
    Q ≠ 0 ∧ MvPolynomial.aeval (fun i : {i // b i = j} ↦ y i.val) Q = 0 ∧
      0 < Q.totalDegree ∧ (Q.totalDegree : ℝ) ≤ A ∧
      (w j : ℝ) * Q.logHeight ≤ A * (P.logHeight + L + 1)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Uniform pointwise affine product theorem. A high-index point over
any extension field admits a bounded equation in one of the original
coordinate blocks. The constant depends only on the coefficient field,
the finite ambient variable type and the index parameter. -/
theorem exists_affine_product_height_constant (θ : ℝ) (hθ : 0 < θ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {m : ℕ} (b : τ → Fin m) (w : Fin m → ℕ) (L : ℕ),
      (∀ j, 0 < w j) → (∀ j, w j ≤ L) →
      ∀ (P : MvPolynomial τ k), P ≠ 0 → (∀ i, P.degreeOf i ≤ w (b i)) →
      (∀ s ≤ Fintype.card τ, ∀ i j : τ, b j < b i →
        (((2*s^2 : ℕ) : ℝ)^(s-1)) * w (b j) < θ^s * w (b i)) →
      ∀ {E : Type u} [Field E] [Algebra k E] (y : τ → E),
        ((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ ≤
          MvPolynomial.weightedIndex (w ∘ b) y (MvPolynomial.map (algebraMap k E) P) →
        HasAffineProductBlockEquation b w P L A y := by
  classical
  obtain ⟨A, hA, huniform⟩ := uniform_oneBlock_cut_bounds (k := k) (τ := τ) hθ
  refine ⟨A, by linarith, ?_⟩
  intro m b w L hw hL P hP hdeg hgap E _ _ y hy
  let R := MvPolynomial τ k
  let p : PrimeSpectrum R := ⟨RingHom.ker (MvPolynomial.aeval y).toRingHom, RingHom.ker_isPrime _⟩
  let W : IrreducibleCloseds (PrimeSpectrum R) :=
    ⟨closure ({p} : Set (PrimeSpectrum R)), isIrreducible_singleton.closure, isClosed_closure⟩
  let t₀ := ((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ
  have hp : p ∈ weightedIndexLocus (w ∘ b) t₀ P :=
    (evaluationPrime_mem_weightedIndexLocus_iff y (w ∘ b) t₀ P).mpr hy
  have hW : (W : Set (PrimeSpectrum R)) ⊆ weightedIndexLocus (w ∘ b) t₀ P :=
    closure_minimal (Set.singleton_subset_iff.mpr hp) (weightedIndexLocus_isClosed _ _ _)
  obtain ⟨t,z,ht,hWz,hproper,hmin,hdeep,Scut,c,hs,hc,hp',hfinite,
      r,pick,e,hdim,hi,hind,he,houtside,hLower,hspos,hSides⟩ :=
    exists_weighted_derivative_oneBlock_equations_with_intrinsic_height b w hw θ hθ P hP hdeg hgap W hW
  let s := z.asIdeal.height.toNat
  let v : Fin s := ⟨0, hspos⟩
  let x := e (.inl v)
  let ell := localCutIntersectionLength
    (Ideal.span (Set.range (fun i : Fin s ↦ ∑ j : Scut, c i.val j • j.val))) z.asIdeal
  let U := Set.range pick
  let : Fintype (Uᶜ : Set τ) := Fintype.ofFinite _
  let ec (i : Fin s) : (Uᶜ : Set τ) := ⟨e (.inl i), houtside i⟩
  have hec : Function.Bijective ec := by
    refine ⟨fun i j h ↦ Sum.inl.inj (e.injective (congrArg Subtype.val h)), ?_⟩
    intro x'
    obtain ⟨a, ha⟩ := e.surjective x'.val
    cases a with
    | inl a => exact ⟨a, Subtype.ext ha⟩
    | inr j => exact (x'.property ⟨j, (he j).symm.trans ha⟩).elim
  have hProd : (∏ i : Fin s, (w (b (e (.inl i))) : ℝ)) =
      ∏ i : (Uᶜ : Set τ), (w (b i.val) : ℝ) :=
    Equiv.prod_comp (Equiv.ofBijective ec hec) (fun i : (Uᶜ : Set τ) ↦ (w (b i.val) : ℝ))
  have hm : θ ^ s * (∏ i : Fin s, (w (b (e (.inl i))) : ℝ)) ≤ (ell.toNat : ℝ) := by
    rw [hProd]
    exact hLower
  obtain ⟨F,Q,hFprim,hFvars,hpos,hQ,heQ,hHQ,hrename,hmem,hb⟩ := hSides v
  have hWmax (j : Fin m) : w j ≤ univ.sup w := le_sup (f := w) (mem_univ j)
  obtain ⟨hQdeg,hQH⟩ := huniform e b w hw v ell.toNat (univ.sup w) P hdeg hWmax hm F Q hb hrename hHQ
  have hpcl : p ∈ closure ({z} : Set (PrimeSpectrum R)) :=
    hWz (subset_closure (Set.mem_singleton p))
  have hinc : z.asIdeal ≤ p.asIdeal := by
    rw [PrimeSpectrum.closure_singleton] at hpcl
    exact (PrimeSpectrum.mem_zeroLocus _ _).mp hpcl
  have hvan : MvPolynomial.aeval (fun i : {i // b i = b x} ↦ y i.val) Q = 0 := by
    change MvPolynomial.aeval (y ∘ (Subtype.val : {i // b i = b x} → τ)) Q = 0
    rw [← MvPolynomial.aeval_rename]
    exact hinc hmem
  have hdegpos : 0 < Q.totalDegree := by
    rw [← heQ] at hpos
    exact hpos.trans_le (degreeOf_le_totalDegree _ _)
  have hsup : univ.sup w ≤ L := Finset.sup_le (fun j _ ↦ hL j)
  have hsupR : ((univ.sup w : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsup
  have hnA : 0 ≤ A := by linarith
  exact ⟨b x, Q, hQ, hvan, hdegpos, hQdeg,
    hQH.trans (mul_le_mul_of_nonneg_left (by linarith) hnA)⟩

/-- The actual abelian adjacent-ratio hypothesis suffices for the pointwise
affine product theorem with the reversed squared weights. The common
positive tensor multiplier is arbitrary. -/
theorem exists_affine_product_adjacent_ratio_constants (θ : ℝ) (hθ : 0 < θ) :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, 1 ≤ C ∧
      ∀ {m : ℕ} (b : τ → Fin (m+1)) (a : Fin (m+1) → ℕ),
      (∀ i, 0 < a i) → (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ) / a i.succ) →
      ∀ D : ℕ, 0 < D →
      let w := fun i : Fin (m+1) ↦ D * (a i.rev)^2
      ∀ L : ℕ, (∀ j, w j ≤ L) →
      ∀ (P : MvPolynomial τ k), P ≠ 0 → (∀ i, P.degreeOf i ≤ w (b i)) →
      ∀ {E : Type u} [Field E] [Algebra k E] (y : τ → E),
        ((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ ≤
          MvPolynomial.weightedIndex (w ∘ b) y (MvPolynomial.map (algebraMap k E) P) →
        HasAffineProductBlockEquation b w P L A y := by
  obtain ⟨A,hA,hPointwise⟩ := exists_affine_product_height_constant (k := k) (τ := τ) θ hθ
  obtain ⟨C,hC,hsep⟩ := exists_projection_separation_constant (Fintype.card τ) hθ
  refine ⟨A,hA,C,hC,?_⟩
  intro m b a ha hadj D hD w L hL P hP hdeg E _ _ y hy
  have hw (j : Fin (m+1)) : 0 < w j := Nat.mul_pos hD (pow_pos (ha j.rev) _)
  have hgap := separated_square_weights_of_adjacent_ratios hθ hC hsep a ha hadj D hD
  exact hPointwise b w L hw hL P hP hdeg
    (fun s hs i j hij ↦ hgap s hs (b i) (b j) hij) y hy

end GonalityDensity

#print axioms GonalityDensity.exists_affine_product_height_constant
#print axioms GonalityDensity.exists_affine_product_adjacent_ratio_constants
