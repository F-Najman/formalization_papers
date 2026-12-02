import DensityMordellLangDerivativeIsolatedPartition
import DensityMordellLangDerivativeParameterCuts
import DensityMordellLangArithmeticResultant

/-! # Isolated arithmetic elimination for the actual derivative cuts -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues TopologicalSpace
open scoped ENNReal Nat

variable {k τ : Type*} [Field k] [NumberField k] [Fintype τ] {s r : ℕ}

local notation "Orig" => MvPolynomial (Fin s ⊕ Fin r) k
local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "Fibre" => MvPolynomial (Fin s) (FractionRing (MvPolynomial (Fin r) k))

/-- The arithmetic eliminant for one transverse coordinate, with the exponent supplied
by the intersection before coordinates were renumbered or parameters inverted. -/
def HasDerivativeIsolatedEliminant
    (f : Fin s → Orig) (p : Ideal Orig) (ell : ℕ∞) (v : Fin s)
    (N : ℕ) (h : ℝ) (M : ℕ) (W : (Fin (r+1) → ℕ) → ℕ) : Prop :=
  let Io := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (f i)))
  let q := p.map (coordinateFibreHom (k := k) (σ := Fin s) (r := r))
  let C₁ := s.multichoose (N+1)
  let C₀ := (s+N).choose N
  ∃ hq : q.IsMaximal, letI := hq
    let B := localCutQuotient q Io
    letI : CommRing B := inferInstanceAs (CommRing (localCutQuotient q Io))
    letI : Algebra K₀ B := inferInstanceAs (Algebra K₀ (localCutQuotient q Io))
    let z : B := algebraMap Fibre B (X v)
    ∃ (hfin : Module.Finite K₀ B) (hloc : IsLocalRing B), letI := hfin; letI := hloc
      ∃ D : MvPolynomial (Fin (r+1)) k, D ≠ 0 ∧
        (Algebra.lsmul K₀ K₀ (IsLocalRing.ResidueField B) z).charpoly ^
          ell.toNat ∣ (Algebra.lmul K₀ B z).charpoly ∧
        (Algebra.lmul K₀ B z).charpoly ∣ normVariableMap (K := K₀) D ∧
        (∀ w, D.weightedTotalDegree w ≤ C₁ * W w + C₀ * w 0) ∧
        D.logHeight ≤ C₁ * (h + totalWeight k * (Real.log 3 + Real.log (2*M+1))) +
          C₀ * totalWeight k * Real.log 2

/-- Polynomial degree in the transverse variables, before passing to the parameter field. -/
noncomputable def derivativeTransverseDegree (P : MvPolynomial τ k) (e : Fin s ⊕ Fin r ≃ τ) : ℕ :=
  ∑ j : Fin s, P.degreeOf (e (.inl j))

/-- Degree cost of the original polynomial in the selected parameter coordinates. -/
noncomputable def derivativeParameterWeight (P : MvPolynomial τ k) (e : Fin s ⊕ Fin r ≃ τ)
    (w : Fin (r+1) → ℕ) : ℕ :=
  P.weightedTotalDegree ((Sum.elim (0 : Fin s → ℕ) (w ∘ Fin.succ)) ∘ e.symm)

/-- Uniform size bound for the supports of the actual derivative cuts. -/
def derivativeCutSupportBound (P : MvPolynomial τ k) : ℕ :=
  (Fintype.card τ + P.totalDegree).choose P.totalDegree

/-- Uniform height budget from the coefficient sums of the selected derivative cuts. -/
noncomputable def derivativeCutHeightBound (P : MvPolynomial τ k)
    (B : ℕ) : ℝ :=
  P.logHeight + totalWeight k * (Real.log B + P.totalDegree * Real.log 2)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Transport the cuts, selected component and original length to a coordinate partition.
Its arithmetic budgets are computed directly from the original polynomial. -/
theorem derivativeCuts_isolated_eliminant_of_partition
    (P : MvPolynomial τ k) (f : Fin s → MvPolynomial τ k)
    (p : Ideal (MvPolynomial τ k)) [p.IsPrime] (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (hheight : p.height = s) (e : Fin s ⊕ Fin r ≃ τ)
    (hi : AlgebraicIndependent k (residueCoordinates p ∘ e ∘ Sum.inr))
    (hdeg : ∀ (i : Fin s) (w : τ → ℕ), (f i).weightedTotalDegree w ≤ P.weightedTotalDegree w)
    {h : ℝ} (hH : ∀ i, (f i).logHeight ≤ h) (v : Fin s) :
    let I := Ideal.span (Set.range f)
    let f' := fun i ↦ rename e.symm (f i)
    let p' := p.map (renameEquiv k e.symm)
    let d := derivativeTransverseDegree P e
    HasDerivativeIsolatedEliminant f' p' (localCutIntersectionLength I p) v
      (∑ _ : Fin s, (d-1)) h (derivativeCutSupportBound P) (derivativeParameterWeight P e) := by
  classical
  intro I f' p' d
  let E := (renameEquiv k e.symm).toRingEquiv
  have hk : RingHom.ker E.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp E.injective
  let : p'.IsPrime := Ideal.map_isPrime_of_surjective (f := E.toRingHom) E.surjective
    (by rw [hk]; exact bot_le)
  have heq : Ideal.span (Set.range f') = I.map E := by
    change Ideal.span (Set.range f') = (Ideal.span (Set.range f)).map E
    rw [Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    rfl
  have hp' : p' ∈ (Ideal.span (Set.range f')).minimalPrimes := by
    rw [heq]
    change p' ∈ (I.map E.toRingHom).minimalPrimes
    rw [Ideal.minimalPrimes_map_of_surjective (f := E.toRingHom) E.surjective, hk, sup_bot_eq]
    exact ⟨p, hp, rfl⟩
  have hheight' : p'.height = s := (E.height_map p).trans hheight
  have hi' := residue_projection_independent_of_rename p e hi
  have hDegree (i : Fin s) :
      (parameterFibreEquation (K := K₀) (f' i)).totalDegree ≤ d := by
    refine (totalDegree_parameterFibreEquation_le_sum_degreeOf (K := K₀) _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    change (rename e.symm (f i)).degreeOf (.inl j) ≤ P.degreeOf (e (.inl j))
    rw [← weightedTotalDegree_piSingle, ← weightedTotalDegree_piSingle,
      weightedTotalDegree_rename_of_injective e.symm.injective]
    have hw : Pi.single (.inl j) (1 : ℕ) ∘ e.symm = Pi.single (e (.inl j)) 1 := by
      funext a
      simp only [Function.comp_apply, Pi.single_apply]
      simp only [e.symm_apply_eq]
    rw [hw]
    exact hdeg i _
  have hH' (i : Fin s) : (f' i).logHeight ≤ h := by
    exact (MvPolynomial.logHeight_rename _ e.symm.injective).le.trans (hH i)
  have hSup (i : Fin s) : (f' i).support.card ≤ derivativeCutSupportBound P := by
    have hh := card_le_choose_of_fibreDegreePool P.totalDegree
      (Function.Embedding.subtype (· ∈ (f i).support)) (fun a ↦
        (le_totalDegree a.property).trans (by
          simpa only [weightedTotalDegree_one] using hdeg i (1 : τ → ℕ)))
    simpa [f', support_rename_of_injective e.symm.injective,
      card_image_of_injective _ (Finsupp.mapDomain_injective e.symm.injective),
      derivativeCutSupportBound] using hh
  have hW (i : Fin s) (w : Fin (r+1) → ℕ) :
      (f' i).weightedTotalDegree (Sum.elim (0 : Fin s → ℕ) (w ∘ Fin.succ)) ≤
        derivativeParameterWeight P e w := by
    change (rename _ (f i)).weightedTotalDegree _ ≤ _
    rw [weightedTotalDegree_rename_of_injective e.symm.injective]
    exact hdeg i _
  have hlen : localCutIntersectionLength I p =
      localCutIntersectionLength (Ideal.span (Set.range f')) p' := by
    rw [heq]
    exact localCutIntersectionLength_map_equiv E I p
  rw [hlen]
  exact isolated_projection_from_original_cuts f' p' hp' hheight' hi' v (fun _ ↦ d)
    hDegree h (derivativeCutSupportBound P) hH' hSup (derivativeParameterWeight P e) hW

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The selected common high-index component has the original derivative-cut
multiplicity and bounded arithmetic eliminants for every transverse coordinate.
The other components of the cuts are unrestricted. -/
theorem exists_weighted_derivative_isolated_eliminants
    {m : ℕ} (b : τ → Fin m) (w : Fin m → ℕ) (hw : ∀ j, 0 < w j)
    (θ : ℝ) (hθ : 0 < θ) (P : MvPolynomial τ k) (hP : P ≠ 0)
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
        let C := max 1 (univ.sup (fun i : Fin s ↦ ∑ j : S, c i.val j))
        (∀ i < s, ∑ j, c i j ≤ (parameterCutIdeal (fun j : S ↦ j.val) c i).minimalPrimes.ncard) ∧
        z.asIdeal ∈ I.minimalPrimes ∧ ell ≠ ⊤ ∧
        ∃ (r : ℕ) (pick : Fin r → τ) (e : Fin s ⊕ Fin r ≃ τ),
          ringKrullDim (MvPolynomial τ k ⧸ z.asIdeal) = (r : WithBot ℕ∞) ∧
          Function.Injective pick ∧ AlgebraicIndependent k (residueCoordinates z.asIdeal ∘ pick) ∧
          (∀ i, e (.inr i) = pick i) ∧ (∀ i, e (.inl i) ∉ Set.range pick) ∧
          (letI : Fintype ((Set.range pick)ᶜ : Set τ) := Fintype.ofFinite _
           θ ^ s * (∏ i : ((Set.range pick)ᶜ : Set τ), (w (b i) : ℝ)) ≤ (ell.toNat : ℝ)) ∧
          ∀ v : Fin s,
            let f' := fun i ↦ rename e.symm (f i)
            let p' := z.asIdeal.map (renameEquiv k e.symm)
            let d := derivativeTransverseDegree P e
            HasDerivativeIsolatedEliminant f' p' ell v (∑ _ : Fin s, (d-1))
              (derivativeCutHeightBound P C) (derivativeCutSupportBound P)
              (derivativeParameterWeight P e) := by
  classical
  obtain ⟨t,z,ht,hWz,hproper,hmin,hdeep,S,c,hs,hc,hsupport,hp,hlen,hlower⟩ :=
    exists_commonIndexPrime_with_bounded_derivative_cuts b w hw θ hθ hP W hW
  refine ⟨t,z,ht,hWz,hproper,hmin,hdeep,S,c,hs,?_⟩
  intro s f I ell C
  have hI : I = parameterCutIdeal (fun j : S ↦ j.val) c s := by
    apply congrArg Ideal.span
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩,
      fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩
  have hp' : z.asIdeal ∈ I.minimalPrimes := hI.symm ▸ hp
  have hEll : ell = localCutIntersectionLength (parameterCutIdeal (fun j : S ↦ j.val) c s) z.asIdeal :=
    congrArg (fun J ↦ localCutIntersectionLength J z.asIdeal) hI
  have hEsc : ell ≠ ⊤ := by rw [hEll]; exact hlen
  have hdeg (i : Fin s) (a : τ → ℕ) : (f i).weightedTotalDegree a ≤ P.weightedTotalDegree a := by
    apply Finset.sup_le
    intro m hm
    obtain ⟨n, hn, hmn⟩ := hsupport i m hm
    have hh := congrArg (Finsupp.weight a) (tsub_add_cancel_of_le hmn)
    rw [map_add] at hh
    exact (by omega : Finsupp.weight a m ≤ Finsupp.weight a n).trans (le_weightedTotalDegree a hn)
  have hH (i : Fin s) : (f i).logHeight ≤ derivativeCutHeightBound P C := by
    apply logHeight_bounded_derivative_cut_le P (w := w ∘ b) (t := t) S hs (c i.val)
    · exact le_max_left 1 _
    · exact (le_sup (f := fun i : Fin s ↦ ∑ j : S, c i.val j) (mem_univ i)).trans
        (le_max_right 1 _)
  obtain ⟨ρ,pick,hdim,hi,hind,hweight⟩ := exists_mixedSlice_weighted_coordinates z.asIdeal b
  obtain ⟨e,he,houtside⟩ := exists_equiv_sum_of_residue_projection z.asIdeal pick hdim hi
  refine ⟨hc,hp',hEsc,ρ,pick,e,hdim,hi,hind,he,houtside,?_,?_⟩
  · rw [hweight w, hEll]
    exact hlower
  · intro v
    have hheight : z.asIdeal.height = s :=
      (ENat.natCast_toNat_eq_self.mpr Ideal.height_ne_top_of_isPrime).symm
    have hind' : AlgebraicIndependent k (residueCoordinates z.asIdeal ∘ e ∘ Sum.inr) := by
      convert hind using 1
      funext j
      exact congrArg (residueCoordinates z.asIdeal) (he j)
    exact derivativeCuts_isolated_eliminant_of_partition P f z.asIdeal hp' hheight e hind' hdeg hH v

end GonalityDensity

#print axioms GonalityDensity.derivativeCuts_isolated_eliminant_of_partition

#print axioms GonalityDensity.exists_weighted_derivative_isolated_eliminants
