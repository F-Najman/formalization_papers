import DensityMordellLangWeightedFormalNorm
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Logic.Equiv.Sum

/-! # Reindexing the weighted jet of a product chart -/

open Finsupp
open scoped ENNReal

namespace GonalityDensity

variable {F σ τ ι : Type*} [Field F]

private theorem weight_embDomain_comp (e : σ ↪ τ) (w : τ → ℝ≥0∞) (d : σ →₀ ℕ) :
    (d.embDomain e).weight w = d.weight (w ∘ e) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.embDomain_add, map_add, ha, hb]
  | single i n => rw [Finsupp.embDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl

/-- Renaming an entire coordinate chart preserves weighted vanishing with
the pulled-back weights. -/
theorem renameEquiv_mem_weightedJetIdeal_iff (e : σ ≃ τ) (w : τ → ℝ≥0∞) (t : ℝ≥0∞)
    (f : MvPowerSeries σ F) :
    MvPowerSeries.renameEquiv F e f ∈ weightedJetIdeal w t ↔
      f ∈ weightedJetIdeal (w ∘ e) t := by
  have he (d : σ →₀ ℕ) :
      MvPowerSeries.coeff (d.embDomain e.toEmbedding) (MvPowerSeries.renameEquiv F e f) =
        MvPowerSeries.coeff d f :=
    MvPowerSeries.coeff_embDomain_rename e.toEmbedding f d
  constructor
  · intro h
    apply mem_weightedJetIdeal_iff.mpr
    intro d hd
    rw [← he]
    exact mem_weightedJetIdeal_iff.mp h _ (weight_embDomain_comp e.toEmbedding w d ▸ hd)
  · intro h
    apply mem_weightedJetIdeal_iff.mpr
    intro d hd
    obtain ⟨a, ha⟩ := (Finsupp.equivCongrLeft e : (σ →₀ ℕ) ≃ (τ →₀ ℕ)).surjective d
    have h' : a.embDomain e.toEmbedding = d := by
      rw [Finsupp.embDomain_eq_mapDomain]
      exact (Finsupp.equivMapDomain_eq_mapDomain e a).symm.trans ha
    rw [← h', he]
    rw [← h', weight_embDomain_comp] at hd
    exact mem_weightedJetIdeal_iff.mp h _ hd

/-- The product-chart indexing by block fibres agrees with the original
unsplit variable indexing in the norm projection. -/
theorem rename_sigmaFiber_mem_weightedJetIdeal_iff (b : σ → ι) (w : ι → ℝ≥0∞) (t : ℝ≥0∞)
    (f : MvPowerSeries (Σ i, {j : σ // b j = i}) F) :
    MvPowerSeries.renameEquiv F (Equiv.sigmaFiberEquiv b) f ∈ weightedJetIdeal (w ∘ b) t ↔
      f ∈ weightedJetIdeal (fun i => w i.1) t := by
  rw [renameEquiv_mem_weightedJetIdeal_iff]
  have h : (w ∘ b) ∘ Equiv.sigmaFiberEquiv b =
      (fun i : Σ i, {j : σ // b j = i} => w i.1) :=
    funext fun i => congrArg w i.2.property
  rw [h]

end GonalityDensity

#print axioms GonalityDensity.rename_sigmaFiber_mem_weightedJetIdeal_iff
