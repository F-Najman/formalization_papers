import DensityMordellLangDerivativeIsolatedBounds
import DensityMordellLangBalancedIsolatedPrimitive

/-! # Balanced primitive bounds for the actual derivative cuts -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues TopologicalSpace
open scoped ENNReal Nat

variable {k τ : Type*} [Field k] [NumberField k] [Fintype τ] {s r : ℕ}

local notation "Orig" => MvPolynomial (Fin s ⊕ Fin r) k
local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "Fibre" => MvPolynomial (Fin s) (FractionRing (MvPolynomial (Fin r) k))

/-- The selected residue and whole local equations in the partitioned parameter
coordinates, with multiplicity computed before either renumbering or localization. -/
def HasBalancedDerivativeIsolatedProjection
    (f : Fin s → Orig) (p : Ideal Orig) (ell : ℕ∞) (v : Fin s)
    (w : Fin s → ℕ) (L : ℕ) (δ : Fin r → ℕ) (h : ℝ) (M : ℕ) : Prop :=
  let Io := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (f i)))
  let q := p.map (coordinateFibreHom (k := k) (σ := Fin s) (r := r))
  ∃ hq : q.IsMaximal, letI := hq
    let B := localCutQuotient q Io
    letI : CommRing B := inferInstanceAs (CommRing (localCutQuotient q Io))
    letI : Algebra K₀ B := inferInstanceAs (Algebra K₀ (localCutQuotient q Io))
    let z : B := algebraMap Fibre (localCutQuotient q Io) (X v)
    ∃ (hfin : Module.Finite K₀ B) (hloc : IsLocalRing B), letI := hfin; letI := hloc
      ∃ F H : MvPolynomial (Fin (r+1)) k,
        ((finSuccEquiv k r) F).IsPrimitive ∧ ((finSuccEquiv k r) H).IsPrimitive ∧
        Associated (normVariableMap (K := K₀) F) (Algebra.lsmul K₀ K₀ (IsLocalRing.ResidueField B) z).charpoly ∧
        Associated (normVariableMap (K := K₀) H) (Algebra.lmul K₀ B z).charpoly ∧
        F ^ ell.toNat ∣ H ∧ BalancedPrimitiveProjectionBounds v w δ L M h ell.toNat F ∧
        BalancedPrimitiveProjectionBounds v w δ L M h 1 H

/-- Positive transverse degree caps from the original polynomial. -/
noncomputable def derivativeTransverseCaps (P : MvPolynomial τ k) (e : Fin s ⊕ Fin r ≃ τ) :
    Fin s → ℕ := fun i ↦ max 1 (P.degreeOf (e (.inl i)))

/-- Parameter degree caps from the original polynomial. -/
noncomputable def derivativeParameterCaps (P : MvPolynomial τ k) (e : Fin s ⊕ Fin r ≃ τ) :
    Fin r → ℕ := fun i ↦ P.degreeOf (e (.inr i))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Apply the balanced local cover after renumbering the coordinates, preserving the
original chosen prime and the local intersection length before parameter inversion. -/
theorem derivativeCuts_balanced_projection_of_partition_with_caps
    (P : MvPolynomial τ k) (f : Fin s → MvPolynomial τ k)
    (p : Ideal (MvPolynomial τ k)) [p.IsPrime] (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (hheight : p.height = s) (e : Fin s ⊕ Fin r ≃ τ)
    (hi : AlgebraicIndependent k (residueCoordinates p ∘ e ∘ Sum.inr))
    (hdeg : ∀ (i : Fin s) (w : τ → ℕ), (f i).weightedTotalDegree w ≤ P.weightedTotalDegree w)
    (w : Fin s → ℕ) (L : ℕ) (δ : Fin r → ℕ)
    (hw : ∀ j, 0 < w j) (hL : ∀ j, w j ≤ L)
    (htr : ∀ j, P.degreeOf (e (.inl j)) ≤ w j)
    (hpar : ∀ j, P.degreeOf (e (.inr j)) ≤ δ j)
    {h : ℝ} (hh : 0 ≤ h) (hH : ∀ i, (f i).logHeight ≤ h) (v : Fin s) :
    let I := Ideal.span (Set.range f)
    let f' := fun i ↦ rename e.symm (f i)
    let p' := p.map (renameEquiv k e.symm)
    HasBalancedDerivativeIsolatedProjection f' p' (localCutIntersectionLength I p) v
      w L δ h (derivativeCutSupportBound P) := by
  classical
  intro I f' p'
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
  have hDegree (i : Fin s) (j : Fin s ⊕ Fin r) :
      (f' i).degreeOf j ≤ P.degreeOf (e j) := by
    change (rename e.symm (f i)).degreeOf j ≤ P.degreeOf (e j)
    rw [← weightedTotalDegree_piSingle, ← weightedTotalDegree_piSingle,
      weightedTotalDegree_rename_of_injective e.symm.injective]
    have hw : Pi.single j (1 : ℕ) ∘ e.symm = Pi.single (e j) 1 := by
      funext a
      simp only [Function.comp_apply, Pi.single_apply, e.symm_apply_eq]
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
  have hlen : localCutIntersectionLength I p =
      localCutIntersectionLength (Ideal.span (Set.range f')) p' := by
    rw [heq]
    exact localCutIntersectionLength_map_equiv E I p
  let Io := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (f' i)))
  let fibreMap := coordinateFibreHom (k := k) (σ := Fin s) (r := r)
  let q := p'.map fibreMap
  have hdis := coordinateParameterSet_disjoint_of_independent p' hi'
  obtain ⟨hq,hmin,hlen'⟩ := coordinateFibre_isolated_with_original_length
    (Ideal.span (Set.range f')) p' hp' (by simpa only [Nat.card_fin] using hheight') hdis
  have hIo : (Ideal.span (Set.range f')).map fibreMap = Io := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hIo] at hmin hlen'
  have hF := exists_balanced_isolated_primitive_projection f' v w L δ hw hL
    (fun i j ↦ (hDegree i (.inl j)).trans (htr j))
    (fun i j ↦ (hDegree i (.inr j)).trans (hpar j))
    h hh (derivativeCutSupportBound P) hH' hSup q hmin
  obtain ⟨hFin,hLocal,F,H,hFp,hHp,hFm,hHm,hFH,hFb,hHb⟩ := hF
  let B := localCutQuotient q Io
  have hlen'' : localCutIntersectionLength I p = Module.length B B := by
    apply hlen.trans (hlen'.trans ?_)
    exact Module.length_eq_of_surjective (M := B)
      (Ideal.Quotient.mk_surjective (I := Io.map (algebraMap Fibre (Localization.AtPrime q))))
  refine ⟨hq,hFin,hLocal,F,H,hFp,hHp,hFm,hHm,?_,?_,hHb⟩
  · rw [hlen'']
    exact hFH
  · rw [hlen'']
    exact hFb

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Apply the balanced local cover after renumbering the coordinates, preserving the
original chosen prime and the local intersection length before parameter inversion. -/
theorem derivativeCuts_balanced_projection_of_partition
    (P : MvPolynomial τ k) (f : Fin s → MvPolynomial τ k)
    (p : Ideal (MvPolynomial τ k)) [p.IsPrime] (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (hheight : p.height = s) (e : Fin s ⊕ Fin r ≃ τ)
    (hi : AlgebraicIndependent k (residueCoordinates p ∘ e ∘ Sum.inr))
    (hdeg : ∀ (i : Fin s) (w : τ → ℕ), (f i).weightedTotalDegree w ≤ P.weightedTotalDegree w)
    {h : ℝ} (hh : 0 ≤ h) (hH : ∀ i, (f i).logHeight ≤ h) (v : Fin s) :
    let I := Ideal.span (Set.range f)
    let f' := fun i ↦ rename e.symm (f i)
    let p' := p.map (renameEquiv k e.symm)
    HasBalancedDerivativeIsolatedProjection f' p' (localCutIntersectionLength I p) v
      (derivativeTransverseCaps P e) (max 1 P.totalDegree) (derivativeParameterCaps P e)
      h (derivativeCutSupportBound P) := by
  exact derivativeCuts_balanced_projection_of_partition_with_caps P f p hp hheight e hi hdeg
    (derivativeTransverseCaps P e) (max 1 P.totalDegree) (derivativeParameterCaps P e)
    (fun j ↦ Nat.zero_lt_one.trans_le (le_max_left 1 _))
    (fun j ↦ max_le_max_left 1 (degreeOf_le_totalDegree _ _))
    (fun j ↦ le_max_right _ _) (fun _ ↦ le_rfl) hh hH v

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The selected common high-index component has the original derivative-cut
multiplicity and bounded arithmetic eliminants for every transverse coordinate.
The other components of the cuts are unrestricted. -/
theorem exists_weighted_derivative_balanced_isolated_projections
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
            HasBalancedDerivativeIsolatedProjection f' p' ell v
              (derivativeTransverseCaps P e) (max 1 P.totalDegree) (derivativeParameterCaps P e)
              (derivativeCutHeightBound P C) (derivativeCutSupportBound P) := by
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
    have hh : 0 ≤ derivativeCutHeightBound P C := by
      have hC : (1 : ℝ) ≤ C := by exact_mod_cast (le_max_left 1 (univ.sup (fun i : Fin s ↦ ∑ j : S, c i.val j)))
      unfold derivativeCutHeightBound
      exact add_nonneg (MvPolynomial.logHeight_nonneg _)
        (mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg hC)
          (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))))
    exact derivativeCuts_balanced_projection_of_partition P f z.asIdeal hp' hheight e hind' hdeg hh hH v

end GonalityDensity

#print axioms GonalityDensity.derivativeCuts_balanced_projection_of_partition
#print axioms GonalityDensity.exists_weighted_derivative_balanced_isolated_projections
