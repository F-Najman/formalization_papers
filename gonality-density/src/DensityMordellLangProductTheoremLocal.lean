import DensityMordellLangBlockWeightProduct

/-! # Common components with the Rémond local multiplicity lower bound -/

namespace GonalityDensity

open Filter TopologicalSpace
open scoped ENNReal Nat

/-- An irreducible high-index subset lies in an actual common component of
two consecutive index loci. At the local ring of its generic prime, the
Hilbert–Samuel multiplicity of the shallow derivative ideal is at least the
threshold gap to the codimension times the product of the block weights
raised to the successive increases in projection codimension. -/
theorem exists_commonIndexPrime_with_blockMultiplicity
    {k σ : Type*} [Field k] [CharZero k] [Finite σ] {m : ℕ}
    (b : σ → Fin m) (w : Fin m → ℕ) (hw : ∀ j, 0 < w j)
    (θ : ℝ) (hθ : 0 < θ) {P : MvPolynomial σ k} (hP : P ≠ 0)
    (W : IrreducibleCloseds (PrimeSpectrum (MvPolynomial σ k)))
    (hW : (W : Set (PrimeSpectrum (MvPolynomial σ k))) ⊆
      weightedIndexLocus (w ∘ b) (((Nat.card σ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ) P) :
    ∃ (t : ℝ≥0∞) (z : PrimeSpectrum (MvPolynomial σ k)) (Q : Polynomial ℝ),
      0 < t ∧
      (W : Set (PrimeSpectrum (MvPolynomial σ k))) ⊆ closure {z} ∧
      closure ({z} : Set (PrimeSpectrum (MvPolynomial σ k))) ≠ Set.univ ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) t P).minimalPrimes ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) (t + ENNReal.ofReal θ) P).minimalPrimes ∧
      let d := z.asIdeal.height.toNat
      let A := Localization.AtPrime z.asIdeal
      let I := (weightedIndexIdeal (w ∘ b) t P).map (algebraMap (MvPolynomial σ k) A)
      Q.natDegree = d ∧
      (∀ᶠ n : ℕ in atTop, Q.eval (n : ℝ) = ((Module.length A (A ⧸ I ^ (n + 1))).toNat : ℝ)) ∧
      θ ^ d * (∏ j : Fin m, (w j : ℝ) ^
        ((coordinateContraction z.asIdeal (coordinateBlockPrefix b ((j : ℕ) + 1))).height.toNat -
          (coordinateContraction z.asIdeal (coordinateBlockPrefix b (j : ℕ))).height.toNat)) ≤
        (d ! : ℝ) * Q.coeff d := by
  obtain ⟨t, z, ht, hSub, hProp, hShallow, hDeepMin, hDeep⟩ :=
    exists_commonPrime_weightedIndexLocus (w ∘ b) (ENNReal.ofReal_pos.mpr hθ) hP W hW
  have hMono : Monotone (coordinateBlockPrefix b) := fun _ _ h _ hi ↦ lt_of_lt_of_le hi h
  have hAll : coordinateBlockPrefix b m = Set.univ := by
    ext i
    exact iff_true_intro (b i).isLt
  obtain ⟨B, hB, hFlag, hHeight, Q, hDegree, hQ, hLow⟩ :=
    exists_indexPrimeHilbertSamuelPolynomial_of_flag z (w ∘ b) (fun i ↦ hw (b i))
      t θ hθ P hShallow hDeep (coordinateBlockPrefix b) hMono m hAll
  refine ⟨t, z, Q, ht, hSub, hProp, hShallow, hDeepMin, ?_⟩
  let d := z.asIdeal.height.toNat
  have hd : d = Nat.card (Bᶜ : Set σ) := by
    change z.asIdeal.height.toNat = _
    rw [hHeight, ENat.toNat_natCast]
  let : Fintype (Bᶜ : Set σ) := Fintype.ofFinite _
  change θ ^ Nat.card (Bᶜ : Set σ) / (Nat.card (Bᶜ : Set σ))! *
    (∏ i : (Bᶜ : Set σ), (w (b i) : ℝ)) ≤ _ at hLow
  rw [prod_transverse_blockWeights_eq_contractionHeight z.asIdeal B b w hB hFlag,
    ← hd, div_mul_eq_mul_div] at hLow
  have hBound := (div_le_iff₀ (by positivity : (0 : ℝ) < (d ! : ℝ))).mp hLow
  have hDegreeEq : Q.natDegree = d := by
    refine le_antisymm (by simpa only [hd] using hDegree) ?_
    apply Polynomial.le_natDegree_of_ne_zero
    apply ne_of_gt
    by_contra! hCoeff
    have hRight : Q.coeff d * (d ! : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hCoeff (by positivity)
    have hLeft : 0 < θ ^ d * (∏ j : Fin m, (w j : ℝ) ^
        ((coordinateContraction z.asIdeal (coordinateBlockPrefix b ((j : ℕ) + 1))).height.toNat -
          (coordinateContraction z.asIdeal (coordinateBlockPrefix b (j : ℕ))).height.toNat)) := by
      apply mul_pos (pow_pos hθ _)
      apply Finset.prod_pos
      intro j _
      exact pow_pos (by exact_mod_cast hw j) _
    exact (not_lt_of_ge (hBound.trans hRight)) hLeft
  exact ⟨hDegreeEq, hQ, hBound.trans_eq (mul_comm _ _)⟩

end GonalityDensity

#print axioms GonalityDensity.exists_commonIndexPrime_with_blockMultiplicity
