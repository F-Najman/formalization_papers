import DensityMordellLangIndexLocus
import DensityMordellLangWeightedJetQuotient

/-! # Derivative ideals and weighted restriction to a transverse coordinate slice -/

open Finset Finsupp MvPolynomial
open scoped ENNReal

namespace GonalityDensity

variable {k σ : Type*} [Field k]

/-- The ideal defining the closed weighted index locus. -/
noncomputable def weightedIndexIdeal (r : σ → ℕ) (t : ℝ≥0∞) (P : MvPolynomial σ k) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span (weightedDerivativeSet r t P)

private theorem derivativeWeight_eq_sum (r : σ → ℕ) (d : σ →₀ ℕ) :
    d.weight (fun i ↦ (r i : ℝ≥0∞)⁻¹) =
      ∑ i ∈ d.support, (d i : ℝ≥0∞) / (r i : ℝ≥0∞) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, div_eq_mul_inv]

/-- The derivative control needed for a common component holds on the
whole defining ideal, by the Hasse composition and product rules. -/
theorem hasseDeriv_mem_weightedIndexIdeal_add
    (r : σ → ℕ) (t ε : ℝ≥0∞) (P : MvPolynomial σ k) {f : MvPolynomial σ k}
    (hf : f ∈ weightedIndexIdeal r t P) (d : σ →₀ ℕ)
    (hd : d.weight (fun i ↦ (r i : ℝ≥0∞)⁻¹) < ε) :
    MvPolynomial.hasseDeriv d f ∈ weightedIndexIdeal r (t + ε) P := by
  classical
  let w : σ → ℝ≥0∞ := fun i ↦ (r i : ℝ≥0∞)⁻¹
  let J := weightedIndexIdeal r (t + ε) P
  have hfs : f ∈ Submodule.span (MvPolynomial σ k) (weightedDerivativeSet r t P) := hf
  suffices ∀ d : σ →₀ ℕ, d.weight w < ε → MvPolynomial.hasseDeriv d f ∈ J from this d hd
  induction hfs using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨ν, hν, rfl⟩ := hg
    intro e he
    rw [← LinearMap.comp_apply, MvPolynomial.hasseDeriv_comp, LinearMap.smul_apply]
    apply nsmul_mem
    apply Ideal.subset_span
    refine ⟨e + ν, ?_, rfl⟩
    rw [← derivativeWeight_eq_sum, map_add, add_comm]
    exact ENNReal.add_lt_add ((derivativeWeight_eq_sum r ν).trans_lt hν) he
  | zero =>
    intro e _
    rw [map_zero]
    exact J.zero_mem
  | add g h hg hh ihg ihh =>
    intro e he
    rw [map_add]
    exact J.add_mem (ihg hg e he) (ihh hh e he)
  | smul a g hg ih =>
    intro e he
    change MvPolynomial.hasseDeriv e (a * g) ∈ J
    rw [MvPolynomial.hasseDeriv_mul]
    apply J.sum_mem
    rintro ⟨u, v⟩ huv
    have hv : v.weight w ≤ e.weight w := by
      rw [← Finset.mem_antidiagonal.mp huv, map_add]
      exact le_add_of_nonneg_left zero_le
    exact J.mul_mem_left _ (ih hg v (hv.trans_lt he))

/-- Substitute the chosen centre in the unused coordinates and retain independent
formal variables in the coordinates indexed by an injection. -/
noncomputable def partialFormalTaylor {F τ : Type*} [Field F] [Algebra k F]
    (a : σ → F) {j : τ → σ} (hj : Function.Injective j) :
    MvPolynomial σ k →+* MvPowerSeries τ F :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp
    ((MvPolynomial.killCompl hj).toRingHom.comp
      ((MvPolynomial.taylor a).toRingHom.comp (MvPolynomial.map (algebraMap k F))))

theorem coeff_partialFormalTaylor {F τ : Type*} [Field F] [Algebra k F]
    (a : σ → F) {j : τ → σ} (hj : Function.Injective j) (f : MvPolynomial σ k)
    (d : τ →₀ ℕ) :
    MvPowerSeries.coeff d (partialFormalTaylor a hj f) =
      MvPolynomial.aeval a (MvPolynomial.hasseDeriv (d.mapDomain j) f) := by
  change MvPowerSeries.coeff d
    ((MvPolynomial.taylor a (MvPolynomial.map (algebraMap k F) f)).killCompl hj :
      MvPowerSeries τ F) = _
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_killCompl, MvPolynomial.coeff_taylor,
    MvPolynomial.hasseDeriv_map, MvPolynomial.eval_map, MvPolynomial.aeval_def]

private theorem weight_mapDomain_eq {τ : Type*} (w : σ → ℝ≥0∞) (j : τ → σ)
    (d : τ →₀ ℕ) : (d.mapDomain j).weight w = d.weight (w ∘ j) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [Finsupp.mapDomain_add, hu, hv]
  | single i n => simp [Finsupp.mapDomain_single, Finsupp.weight_single]

/-- At any point in the deeper index locus, the defining ideal of the
shallower locus has the full weighted vanishing on each coordinate slice. -/
theorem map_weightedIndexIdeal_partialFormalTaylor_le {F τ : Type*}
    [Field F] [Algebra k F] (a : σ → F) {j : τ → σ} (hj : Function.Injective j)
    (r : σ → ℕ) (t ε : ℝ≥0∞) (P : MvPolynomial σ k)
    (ha : t + ε ≤ MvPolynomial.weightedIndex r a (MvPolynomial.map (algebraMap k F) P)) :
    Ideal.map (partialFormalTaylor a hj) (weightedIndexIdeal r t P) ≤
      weightedJetIdeal (fun i ↦ (r (j i) : ℝ≥0∞)⁻¹) ε := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  apply mem_weightedJetIdeal_iff.mpr
  intro d hd
  rw [coeff_partialFormalTaylor]
  have hD : (d.mapDomain j).weight (fun i ↦ (r i : ℝ≥0∞)⁻¹) < ε :=
    (weight_mapDomain_eq _ j d).trans_lt hd
  have hmem := hasseDeriv_mem_weightedIndexIdeal_add r t ε P hf _ hD
  let z : PrimeSpectrum (MvPolynomial σ k) :=
    ⟨RingHom.ker (MvPolynomial.aeval a).toRingHom, RingHom.ker_isPrime _⟩
  have hz : z ∈ weightedIndexLocus r (t + ε) P :=
    (evaluationPrime_mem_weightedIndexLocus_iff a r (t + ε) P).mpr ha
  have hJ : weightedIndexIdeal r (t + ε) P ≤ z.asIdeal :=
    Ideal.span_le.mpr ((PrimeSpectrum.mem_zeroLocus _ _).mp hz)
  exact hJ hmem

end GonalityDensity

#print axioms GonalityDensity.hasseDeriv_mem_weightedIndexIdeal_add
#print axioms GonalityDensity.map_weightedIndexIdeal_partialFormalTaylor_le
