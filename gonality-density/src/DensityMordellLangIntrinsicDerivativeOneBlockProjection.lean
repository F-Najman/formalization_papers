import DensityMordellLangDerivativeOneBlockProjection
import DensityMordellLangDegreeDerivativeParameterCuts

/-! # Intrinsic heights in the one-block derivative projection -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues TopologicalSpace
open scoped ENNReal Polynomial Nat

variable {k τ : Type*} [Field k] [NumberField k]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The actual derivative cuts at a common high-index component give a bounded
equation on each transverse coordinate's original block. The separation of early
and late weights is imposed only through the numerical gap needed by the degree bound. -/
theorem exists_weighted_derivative_oneBlock_equations_with_intrinsic_height
    [Fintype τ] {m : ℕ} (b : τ → Fin m) (w : Fin m → ℕ) (hw : ∀ j, 0 < w j)
    (θ : ℝ) (hθ : 0 < θ) (P : MvPolynomial τ k) (hP : P ≠ 0)
    (hdegP : ∀ i, P.degreeOf i ≤ w (b i))
    (hgap : ∀ n : ℕ, n ≤ Fintype.card τ → ∀ i j : τ, b j < b i →
      (((2*n^2 : ℕ) : ℝ)^(n-1)) * w (b j) < θ^n*w (b i))
    (W : IrreducibleCloseds (PrimeSpectrum (MvPolynomial τ k)))
    (hW : (W : Set (PrimeSpectrum (MvPolynomial τ k))) ⊆
      weightedIndexLocus (w ∘ b) (((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ) P) :
    ∃ (t : ℝ≥0∞) (z : PrimeSpectrum (MvPolynomial τ k)),
      0 < t ∧ (W : Set (PrimeSpectrum (MvPolynomial τ k))) ⊆ closure {z} ∧
      closure ({z} : Set (PrimeSpectrum (MvPolynomial τ k))) ≠ Set.univ ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) t P).minimalPrimes ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) (t + ENNReal.ofReal θ) P).minimalPrimes ∧
      ∃ (S : Finset (MvPolynomial τ k)) (c : ℕ → S → ℕ),
        (S : Set _) ⊆ weightedDerivativeSet (w ∘ b) t P ∧
        let s := z.asIdeal.height.toNat
        let f := fun i : Fin s ↦ ∑ j : S, c i.val j • j.val
        let I := Ideal.span (Set.range f)
        let ell := localCutIntersectionLength I z.asIdeal
        let C := degreeComponentBudget (Nat.card τ) P.totalDegree
        (∀ i < s, ∑ j, c i j ≤ C) ∧
        z.asIdeal ∈ I.minimalPrimes ∧ ell ≠ ⊤ ∧
        ∃ (r : ℕ) (pick : Fin r → τ) (e : Fin s ⊕ Fin r ≃ τ),
          ringKrullDim (MvPolynomial τ k ⧸ z.asIdeal) = (r : WithBot ℕ∞) ∧
          Function.Injective pick ∧ AlgebraicIndependent k (residueCoordinates z.asIdeal ∘ pick) ∧
          (∀ i, e (.inr i) = pick i) ∧ (∀ i, e (.inl i) ∉ Set.range pick) ∧
          (letI : Fintype ((Set.range pick)ᶜ : Set τ) := Fintype.ofFinite _
           θ ^ s * (∏ i : ((Set.range pick)ᶜ : Set τ), (w (b i) : ℝ)) ≤ (ell.toNat : ℝ)) ∧
          0 < s ∧ ∀ v : Fin s,
            HasDerivativeOneBlockEquation z.asIdeal ell e b v
              (fun j ↦ w (b (e (.inl j)))) (fun j ↦ w (b (e (.inr j))))
              (univ.sup w) (derivativeCutSupportBound P) (derivativeCutHeightBound P C) := by
  classical
  obtain ⟨t,z,ht,hWz,hproper,hmin,hdeep,Scut,c,hs,hc,hsupport,hp,hlen,hlower⟩ :=
    exists_commonIndexPrime_with_degree_bounded_derivative_cuts b w hw θ hθ hP W hW
  refine ⟨t,z,ht,hWz,hproper,hmin,hdeep,Scut,c,hs,?_⟩
  intro s f I ell C
  have hI : I = parameterCutIdeal (fun j : Scut ↦ j.val) c s := by
    apply congrArg Ideal.span
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩,
      fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩
  have hp' : z.asIdeal ∈ I.minimalPrimes := hI.symm ▸ hp
  have hEll : ell = localCutIntersectionLength (parameterCutIdeal (fun j : Scut ↦ j.val) c s) z.asIdeal :=
    congrArg (fun J ↦ localCutIntersectionLength J z.asIdeal) hI
  have hEsc : ell ≠ ⊤ := by rw [hEll]; exact hlen
  have hdeg (i : Fin s) (a : τ → ℕ) : (f i).weightedTotalDegree a ≤ P.weightedTotalDegree a := by
    apply Finset.sup_le
    intro m hm
    obtain ⟨n, hn, hmn⟩ := hsupport i m hm
    have hh := congrArg (Finsupp.weight a) (tsub_add_cancel_of_le hmn)
    rw [map_add] at hh
    exact (by omega : Finsupp.weight a m ≤ Finsupp.weight a n).trans (le_weightedTotalDegree a hn)
  have hCpos : 1 ≤ C := Nat.succ_le_of_lt (by dsimp [C, degreeComponentBudget]; positivity)
  have hH (i : Fin s) : (f i).logHeight ≤ derivativeCutHeightBound P C :=
    logHeight_bounded_derivative_cut_le P (w := w ∘ b) (t := t) Scut hs (c i.val)
      hCpos (hc i.val i.isLt)
  obtain ⟨ρ,pick,hdim,hi,hind,hflag⟩ := exists_mixedSlice_flagged_coordinates z.asIdeal b
  obtain ⟨e,he,houtside⟩ := exists_equiv_sum_of_residue_projection z.asIdeal pick hdim hi
  let S := Set.range pick
  let ePick : Fin ρ ≃ S := Equiv.ofInjective pick hi
  have hOn : AlgebraicIndepOn k (residueCoordinates z.asIdeal) S := by
    change AlgebraicIndependent k (fun i : S => residueCoordinates z.asIdeal i)
    convert hind.comp ePick.symm ePick.symm.injective using 1
    funext i
    change residueCoordinates z.asIdeal i = residueCoordinates z.asIdeal (ePick (ePick.symm i) : S)
    rw [ePick.apply_symm_apply]
  let : Fintype (Sᶜ : Set τ) := Fintype.ofFinite _
  have hweight := prod_transverse_blockWeights_eq_contractionHeight z.asIdeal S b w hOn hflag
  have hLower : θ ^ s * (∏ i : (Sᶜ : Set τ), (w (b i) : ℝ)) ≤ (ell.toNat : ℝ) := by
    rw [hweight, hEll]
    exact hlower
  have hheight : z.asIdeal.height = s :=
    (ENat.natCast_toNat_eq_self.mpr Ideal.height_ne_top_of_isPrime).symm
  have hsp : 0 < s := by
    by_contra! h
    have hb : z.asIdeal = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp (by simpa [Nat.eq_zero_of_le_zero h] using hheight)
    exact hproper (by rw [PrimeSpectrum.closure_singleton, hb, PrimeSpectrum.zeroLocus_bot])
  refine ⟨hc,hp',hEsc,ρ,pick,e,hdim,hi,hind,he,houtside,hLower,hsp,?_⟩
  let w' (j : Fin s) := w (b (e (.inl j)))
  let δ (j : Fin ρ) := w (b (e (.inr j)))
  let h := derivativeCutHeightBound P C
  have hh : 0 ≤ h := by
    have hC : (1 : ℝ) ≤ C := by exact_mod_cast hCpos
    unfold h derivativeCutHeightBound
    exact add_nonneg (MvPolynomial.logHeight_nonneg _)
      (mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg hC)
        (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))))
  have hind' : AlgebraicIndependent k (residueCoordinates z.asIdeal ∘ e ∘ Sum.inr) := by
    convert hind using 1
    funext j
    exact congrArg (residueCoordinates z.asIdeal) (he j)
  let ec (i : Fin s) : (Sᶜ : Set τ) := ⟨e (.inl i), houtside i⟩
  have hec : Function.Bijective ec := by
    refine ⟨fun i j h ↦ Sum.inl.inj (e.injective (congrArg Subtype.val h)), ?_⟩
    intro x
    obtain ⟨a, ha⟩ := e.surjective x.val
    cases a with
    | inl a => exact ⟨a, Subtype.ext ha⟩
    | inr j => exact (x.property ⟨j, (he j).symm.trans ha⟩).elim
  have hProd : (∏ i, (w' i : ℝ)) = ∏ i : (Sᶜ : Set τ), (w (b i) : ℝ) :=
    Equiv.prod_comp (Equiv.ofBijective ec hec) (fun i : (Sᶜ : Set τ) ↦ (w (b i) : ℝ))
  have hsle : s ≤ Fintype.card τ := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i : Fin s ↦ e (.inl i)) (e.injective.comp Sum.inl_injective)
  intro v
  have hbal := derivativeCuts_balanced_projection_of_partition_with_caps P f z.asIdeal
    hp' hheight e hind' hdeg w' (univ.sup w) δ
    (fun j ↦ hw (b (e (.inl j)))) (fun j ↦ le_sup (f := w) (mem_univ _))
    (fun j ↦ hdegP _) (fun j ↦ hdegP _) hh hH v
  let U : Set (Fin ρ) := {j | b (e (.inr j)) ≤ b (e (.inl v))}
  have hRange : Set.range (fun j : U ↦ residueCoordinates z.asIdeal (e (.inr j.val))) =
      residueCoordinates z.asIdeal '' (Set.range pick ∩ coordinateBlockPrefix b ((b (e (.inl v))).val+1)) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨e (.inr j.val), ⟨⟨j.val, (he j.val).symm⟩, Nat.lt_succ_of_le j.property⟩, rfl⟩
    · rintro ⟨i,⟨⟨j,rfl⟩,hj⟩,rfl⟩
      have hh' : b (e (.inr j)) ≤ b (e (.inl v)) := by
        rw [he]
        exact Nat.le_of_lt_succ hj
      refine ⟨⟨j,hh'⟩, ?_⟩
      exact congrArg (residueCoordinates z.asIdeal) (he j)
  have hn : (b (e (.inl v))).val + 1 ≤ m := (b (e (.inl v))).isLt
  have hv : e (.inl v) ∈ coordinateBlockPrefix b ((b (e (.inl v))).val+1) := Nat.lt_succ_self _
  have hAlg := hRange.symm ▸ hflag _ hn _ hv
  exact derivative_side_equation_from_balanced_projection _ z.asIdeal e b v hind' ell w' δ
    (univ.sup w) (derivativeCutSupportBound P) h (θ ^ s) (fun j ↦ hw (b (e (.inl j))))
    (by rw [hProd]; exact hLower)
    (fun j hj ↦ hgap s hsle (e (.inl v)) (e (.inr j)) hj) hAlg hbal

end GonalityDensity

#print axioms GonalityDensity.exists_weighted_derivative_oneBlock_equations_with_intrinsic_height
