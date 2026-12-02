import DensityMordellLangLocalizedJetInput
import DensityMordellLangUniformJetCount

/-! # Weighted jet threshold on the original selected coordinate domains -/

open Finset MvPolynomial Finsupp Height Height.AdmissibleAbsValues NumberField
open scoped ENNReal

namespace GonalityDensity

theorem totalDegree_le_sum_monomialBlockDegree {k κ τ : Type*} [Field k] [Fintype κ]
    (b : τ → κ) (P : MvPolynomial τ k) (R : κ → ℕ)
    (h : ∀ m ∈ P.support, ∀ i, monomialBlockDegree b m i ≤ R i) :
    P.totalDegree ≤ ∑ i, R i := by
  classical
  apply Finset.sup_le
  intro m hm
  have he : ∑ i, monomialBlockDegree b m i = m.degree := by
    simp only [monomialBlockDegree,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [Finsupp.degree_apply]
  change m.degree ≤ _
  rw [← he]
  exact Finset.sum_le_sum (s := (univ : Finset κ)) (fun i _ ↦ h m hm i)

variable {F k κ J : Type*} [Field F] [NumberField F] [Field k] [Algebra k F]
  [Fintype κ] [Finite J] {A σ η : κ → Type*}
  [∀ i, Fintype (σ i)] [∀ i, Fintype (η i)] [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra (MvPolynomial (σ i) k) (A i)]
  [∀ i, IsScalarTower k (MvPolynomial (σ i) k) (A i)]



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The nonzero-derivative open on each factor suffices for the weighted jet estimate.
All coefficient and point heights are computed on the original chart. -/
theorem mem_weightedJetIdeal_of_localized_chart_height_gap
    (φ : ∀ i, A i →ₐ[k] F) (τ : ∀ i, A i →ₐ[k] MvPowerSeries (σ i) F)
    (hτ₀ : ∀ i a, MvPowerSeries.constantCoeff (τ i a) = φ i a)
    (hτX : ∀ (i : κ) (j : σ i), τ i (etaleCoordinate (k := k) j) =
      MvPowerSeries.C (φ i (etaleCoordinate (k := k) j)) + MvPowerSeries.X j)
    (y : ∀ i, η i → A i) (P : ∀ i, η i → MvPolynomial (Option (σ i)) k)
    (hP : ∀ i j, aeval (fun l => l.elim (y i j) (etaleCoordinate (k := k))) (P i j) = 0)
    (hR : ∀ i j, φ i (aeval (fun l => l.elim (y i j) (etaleCoordinate (k := k)))
      (pderiv none (P i j))) ≠ 0)
    (v : ∀ i, A i) (hv : ∀ i, φ i (v i) ≠ 0)
    (hEt : ∀ i, Algebra.FormallyEtale (MvPolynomial (σ i) k) (Localization.Away (v i)))
    (D S : κ → ℕ) (hD : ∀ i j, (P i j).totalDegree ≤ D i)
    (hS : ∀ i j, (P i j).support.card ≤ S i)
    (R : κ → ℕ) (Q : J → MvPolynomial (Σ i, η i) F)
    (hQ : ∀ j, ∀ m ∈ (Q j).support, ∀ i, monomialBlockDegree Sigma.fst m i ≤ R i)
    (a : κ → ℕ) (ha : ∀ i, 0 < a i) (degree : ℕ) (hDegree : 0 < degree)
    (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1)
    (f : MvPowerSeries (Σ i, σ i) F) (g : J → MvPowerSeries (Σ i, σ i) F)
    (hFrames : ∀ j, g j * f = aeval (blockEtaleFormalCoordinate τ y) (Q j))
    (hGap :
      let c (q : Σ j : J, (Q j).support) := (Q q.1).coeff q.2
      let x (j : Σ i, η i) := φ j.1 (y j.1 j.2)
      let K (i : κ) := etaleJetRadiusConstant (D i) (S i) (Fintype.card (σ i))
      let E (i : κ) := 2 * (D i + 2)
      totalWeight F * (((Fintype.card (Σ i, η i) + Fintype.card (Σ i, σ i)) *
          (∑ i, R i) + ∑ i, degree * (a i)^2 : ℕ) : ℝ) * Real.log 2 +
        logHeightAff c + (∑ i, R i * logHeightAff (fun j : {j // j.1 = i} => x j.val)) +
        t * (∑ i, (↑(degree * (a i)^2) : ℝ) *
          (totalWeight F * Real.log (K i) + E i * logHeightAff (etaleJetHeightInput (φ i) (y i) (P i)))) <
          Height.logHeight (fun j => MvPowerSeries.constantCoeff (g j))) :
    f ∈ weightedJetIdeal (fun i => (↑(degree * (a i.1)^2) : ℝ≥0∞)⁻¹) (ENNReal.ofReal t) := by
  classical
  let B (i : κ) := Localization.Away (v i)
  let j (i : κ) := IsScalarTower.toAlgHom k (A i) (B i)
  choose φ' τ' hφ hτ hc hX hEv hInp using fun i ↦
    exists_localized_chart_jet_data (φ i) (τ i) (hτ₀ i) (hτX i) (v i) (hv i) (y i) (P i)
  let y' (i : κ) := j i ∘ y i
  have hφ' (i : κ) (z : A i) : φ' i (j i z) = φ i z := hφ i z
  have hE (i : κ) (a : η i) (T : MvPolynomial (Option (σ i)) k) :
      aeval (fun q ↦ q.elim (y' i a) (etaleCoordinate (k := k))) T =
        j i (aeval (fun q ↦ q.elim (y i a) (etaleCoordinate (k := k))) T) := hEv i a T
  have hp (i : κ) (a : η i) :
      aeval (fun q ↦ q.elim (y' i a) (etaleCoordinate (k := k))) (P i a) = 0 := by
    rw [hE i a (P i a),hP,map_zero]
  have hr (i : κ) (a : η i) :
      φ' i (aeval (fun q ↦ q.elim (y' i a) (etaleCoordinate (k := k))) (pderiv none (P i a))) ≠ 0 := by
    rw [hE i a _,hφ']; exact hR _ _
  let M := (Fintype.card (Σ i, η i) + Fintype.card (Σ i, σ i))*(∑ i, R i) + ∑ i, degree*(a i)^2
  have hC (z : J) (e : (Σ i, σ i) →₀ ℕ) (he : e.weight
      (fun i ↦ ((degree * (a i.1)^2 : ℕ) : ℝ≥0∞)⁻¹) < ENNReal.ofReal t) :
      formalPolynomialJetCount (Q z) e ≤ 2^M := by
    apply (formalPolynomialJetCount_le_two_pow _ _).trans
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.add_le_add (Nat.mul_le_mul_left _
      (totalDegree_le_sum_monomialBlockDegree Sigma.fst (Q z) R (hQ z)))
    exact degree_le_sum_of_low_reciprocal_index _ (fun i ↦ Nat.mul_pos hDegree (pow_pos (ha i) _)) t ht₁ e he
  have hF (z : J) : g z * f = aeval (blockEtaleFormalCoordinate τ' y') (Q z) := by
    rw [hFrames]
    apply congrArg (fun x ↦ aeval x (Q z))
    funext a
    exact congrArg (MvPowerSeries.rename (Function.Embedding.sigmaMk a.1)) (hτ a.1 (y a.1 a.2)).symm
  let (i : κ) : Algebra.FormallyEtale (MvPolynomial (σ i) k) (B i) := hEt i
  apply mem_weightedJetIdeal_of_vojtaReciprocal_frame_height_threshold φ' τ' hc hX y' P hp hr
    D S hD hS R Q hQ a ha degree hDegree t ht (2^M) hC f g hF
  dsimp only at hGap ⊢
  have hargs (i : κ) : etaleJetHeightInput (φ' i) (y' i) (P i) = etaleJetHeightInput (φ i) (y i) (P i) := hInp i
  simp only [hargs,y',Function.comp_apply,hφ',Nat.cast_pow,Nat.cast_ofNat]
  rw [max_eq_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)),Real.log_pow]
  simpa only [M,mul_assoc] using hGap

end GonalityDensity

#print axioms GonalityDensity.mem_weightedJetIdeal_of_localized_chart_height_gap
