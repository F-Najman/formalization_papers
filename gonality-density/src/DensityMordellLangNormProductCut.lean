import DensityMordellLangAffineProductTheorem
import DensityMordellLangEtaleCoordinateFieldNorm

/-! # Absorbing the fixed costs of a finite projection in the product theorem -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped ENNReal

/-- A cutting equation for an extension-field point, measured against a
prescribed upper bound for the input height. -/
def HasBoundedBlockCut {k τ F : Type*} [Field k] [NumberField k] [Field F] [Algebra k F]
    {m : ℕ} (block : τ → Fin m) (w : Fin m → ℕ) (y : τ → F) (A H : ℝ) : Prop :=
  ∃ (j : Fin m) (Q : MvPolynomial {i // block i = j} k), Q ≠ 0 ∧
    MvPolynomial.aeval (fun i : {i // block i = j} ↦ y i.val) Q = 0 ∧
    0 < Q.totalDegree ∧ (Q.totalDegree : ℝ) ≤ A ∧ (w j : ℝ)*Q.logHeight ≤ A*H

/-- The additive coordinate-degree costs of a fixed norm form are absorbed
in a common tensor multiplier. The height constants and adjacent-ratio
threshold are chosen before the weights, the points and the polynomials. -/
theorem exists_block_cut_after_norm_degree_overhead {k τ F : Type*}
    [Field k] [NumberField k] [Fintype τ] [Field F] [Algebra k F]
    (E : τ → ℕ) (d : ℕ) (U θ : ℝ) (hθ : 0 < θ) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℕ, 1 ≤ C ∧
      ∀ {m : ℕ} (block : τ → Fin (m+1)) (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
        (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ) / a i.succ) →
      ∀ D : ℕ, 0 < D →
        let w := fun i : Fin (m+1) ↦ D*(a i.rev)^2
        ∀ L : ℕ, (∀ j, w j ≤ L) →
        ∀ (P : MvPolynomial τ k) (H : ℝ) (y : τ → F),
          P ≠ 0 → 0 ≤ H → (∀ i, P.degreeOf i ≤ E i + d*w (block i)) →
          P.logHeight ≤ U*(H+L+1) →
          ((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ ≤
            weightedIndex (w ∘ block) y (MvPolynomial.map (algebraMap k F) P) →
          HasBoundedBlockCut (k := k) block w y B (H+L+1) := by
  classical
  let M := univ.sup E + d + 1
  have hM : 0 < M := Nat.succ_pos _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨A,hA,C,hC,hprod⟩ := exists_affine_product_adjacent_ratio_constants
    (k := k) (τ := τ) (θ / M) (div_pos hθ hMr)
  let B := A*(max 0 U + M + 1)
  have hAB : A ≤ B := by
    change A ≤ A*(max 0 U+M+1)
    exact le_mul_of_one_le_right hA.le (by have := le_max_left 0 U; linarith)
  refine ⟨B,hA.trans_le hAB,C,hC,?_⟩
  intro m block a ha hadj D hD w L hL P H y hP hH hdeg hheight hindex
  let w' := fun i : Fin (m+1) ↦ (M*D)*(a i.rev)^2
  have hw (i) : 0 < w i := Nat.mul_pos hD (pow_pos (ha _) _)
  have hw' (i) : w' i = M*w i := Nat.mul_assoc _ _ _
  have hcap (i) : P.degreeOf i ≤ w' (block i) := by
    rw [hw']; apply (hdeg _).trans
    have hu := le_sup (f := E) (mem_univ i)
    have hEu : E i ≤ univ.sup E * w (block i) :=
      hu.trans (Nat.le_mul_of_pos_right _ (hw _))
    dsimp [M]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have hscaled : weightedIndex (w' ∘ block) y (MvPolynomial.map (algebraMap k F) P) =
      weightedIndex (w ∘ block) y (MvPolynomial.map (algebraMap k F) P) / M := by
    rw [← weightedIndex_smul_weight]
    congr 1
    funext j
    exact hw' _
  have hi : ((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (θ / M) ≤
      weightedIndex (w' ∘ block) y (MvPolynomial.map (algebraMap k F) P) := by
    rw [hscaled, ENNReal.ofReal_div_of_pos hMr, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      (mul_le_mul_left hindex ((M : ℝ≥0∞)⁻¹))
  obtain ⟨j,Q,hQ,hQy,hpos,hQdeg,hQH⟩ :=
    hprod block a ha hadj (M*D) (Nat.mul_pos hM hD) (M*L)
      (fun i ↦ (hw' i).trans_le (Nat.mul_le_mul_left M (hL i))) P hP hcap y hi
  refine ⟨j,Q,hQ,hQy,hpos,hQdeg.trans hAB,?_⟩
  have hwle : w j ≤ w' j := by rw [hw']; exact Nat.le_mul_of_pos_left _ hM
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hwle : (w j : ℝ) ≤ w' j) Q.logHeight_nonneg).trans
  apply hQH.trans
  change A * (P.logHeight + (M*L : ℕ) + 1) ≤ _
  rw [Nat.cast_mul]
  have hHL : 0 ≤ H+L+1 := by positivity
  have hu : U*(H+L+1) ≤ max 0 U*(H+L+1) := mul_le_mul_of_nonneg_right (le_max_right _ _) hHL
  dsimp [B]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  calc P.logHeight + (M:ℝ)*L + 1 ≤ max 0 U*(H+L+1) + M*(H+L+1) + (H+L+1) := by
         gcongr
         · exact hheight.trans hu
         · linarith
         · linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
       _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- On a fixed finite projection the norm form and the constants are chosen
before the étale chart, the point, the tensor degree, and the section.
A high-index branch of a nonzero section then yields a cutting equation in
one original block, bounded using the section's own coefficient height. -/
theorem exists_uniform_block_cut_on_finite_projection
    {k F σ K L A ι : Type*} [Field k] [NumberField k] [Field F] [Algebra k F]
    [Fintype σ] [Fintype ι] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    [Field K] [Algebra k K] [Algebra (MvPolynomial σ k) K]
    [IsFractionRing (MvPolynomial σ k) K] [IsScalarTower k (MvPolynomial σ k) K]
    [Field L] [Algebra (MvPolynomial σ k) L] [Algebra A L] [Algebra K L]
    [IsFractionRing A L]
    [IsScalarTower (MvPolynomial σ k) A L] [IsScalarTower (MvPolynomial σ k) K L]
    [FiniteDimensional K L]
    (b : ι → A) (hb : ∀ i, IsIntegral (MvPolynomial σ k) (b i)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℕ, 1 ≤ C ∧
      ∀ {A' : Type*} [CommRing A'] [Algebra k A'] [Algebra (MvPolynomial σ k) A']
      [IsScalarTower k (MvPolynomial σ k) A'] [Algebra.FormallyEtale (MvPolynomial σ k) A']
      (j : A →ₐ[MvPolynomial σ k] A') (φ : A' →ₐ[k] F),
        let y := fun i ↦ φ (algebraMap (MvPolynomial σ k) A' (X i))
        ∃ τ : A →ₐ[k] MvPowerSeries σ F, (∀ a, MvPowerSeries.constantCoeff (τ a) = φ (j a)) ∧
          ∀ {m : ℕ} (block : σ → Fin (m+1)) (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
            (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ) / a i.succ) →
          ∀ D : ℕ, 0 < D →
            let w := fun i : Fin (m+1) ↦ D*(a i.rev)^2
            ∀ L₀ : ℕ, (∀ i, w i ≤ L₀) →
            ∀ {U : Type*} [Finite U] (c : U → k) (P : ι → MvPolynomial σ k),
              c ≠ 0 → (∀ i l, (P i).degreeOf l ≤ w (block l)) →
              (∀ i d, (P i).coeff d = 0 ∨ ∃ u, (P i).coeff d = c u) →
              let v := ∑ i, algebraMap (MvPolynomial σ k) A (P i) * b i
              v ≠ 0 →
              τ v ∈ weightedJetIdeal (fun i ↦ (w (block i) : ℝ≥0∞)⁻¹)
                (((Nat.card σ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ) →
              HasBoundedBlockCut (k := k) block w y B (Height.logHeight c + L₀ + 1) := by
  classical
  obtain ⟨Q,hQ,hform⟩ := exists_coordinateFieldNormForm_with_weightedIndex
    (F := F) (K := K) (L := L) b hb
  obtain ⟨E,H₀,hEstimate⟩ := exists_uniform_polynomialFormBounds Q hQ
  let d := Module.finrank K L
  let T : ℝ := totalWeight k
  let V := d + max 0 H₀ + T*d*(Fintype.card σ)*Real.log 2
  obtain ⟨B,hB,C,hC,hcut⟩ := exists_block_cut_after_norm_degree_overhead
    (k := k) (F := F) E d V θ hθ
  refine ⟨B,hB,C,hC,?_⟩
  intro A' _ _ _ _ _ j φ y
  obtain ⟨τ',hτ',hcoord'⟩ := exists_etaleFormalExpansion (σ := σ) φ
  let τ := τ'.comp (j.restrictScalars k)
  refine ⟨τ,fun a ↦ hτ' (j a),?_⟩
  intro m block a ha hadj D hD w L₀ hL U _ c P hc hdeg hcoeff v hv hjet
  let N := MvPolynomial.eval P Q
  obtain ⟨hNorm,hindex⟩ := hform P
  obtain ⟨hNdeg,hNH⟩ := hEstimate c (w ∘ block) P hc hdeg hcoeff
  have hn : N ≠ 0 := by
    intro hz
    change algebraMap (MvPolynomial σ k) K N = Algebra.norm K (algebraMap A L v) at hNorm
    rw [hz,map_zero] at hNorm
    exact (Algebra.norm_ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hv)) hNorm.symm
  have hy := hindex y τ (fun i ↦ by
    change τ' (j (algebraMap (MvPolynomial σ k) A (X i))) = _
    rw [j.commutes]
    exact hcoord' i) (w ∘ block) _ hjet
  apply hcut block a ha hadj D hD L₀ hL N (Height.logHeight c) y hn (by positivity) hNdeg _ hy
  let H := Height.logHeight c + L₀ + 1
  have hH : 0 ≤ Height.logHeight c := by positivity
  have hL₀ : (0 : ℝ) ≤ L₀ := by positivity
  have h1 : 1 ≤ H := by dsimp [H]; linarith
  have h₂ : Height.logHeight c ≤ H := by dsimp [H]; linarith
  have h₃ : (L₀ : ℝ) ≤ H := by dsimp [H]; linarith
  have hs : ∑ i : σ, ((w ∘ block) i : ℝ) ≤ Fintype.card σ * H := by
    simpa using sum_le_sum (s := (univ : Finset σ)) (fun l _ ↦
      (show ((w ∘ block) l : ℝ) ≤ L₀ by exact_mod_cast hL _).trans h₃)
  apply hNH.trans
  change (d : ℝ)*Height.logHeight c + H₀ + T*d*_ * Real.log 2 ≤ V*H
  calc _ ≤ (d : ℝ)*H + max 0 H₀*H + T*d*(Fintype.card σ*H)*Real.log 2 := by
            gcongr
            calc H₀ ≤ max 0 H₀ := le_max_right _ _
                 _ ≤ max 0 H₀*H := le_mul_of_one_le_right (le_max_left _ _) h1
       _ = _ := by dsimp [V]; ring


end GonalityDensity

#print axioms GonalityDensity.exists_block_cut_after_norm_degree_overhead

#print axioms GonalityDensity.exists_uniform_block_cut_on_finite_projection
