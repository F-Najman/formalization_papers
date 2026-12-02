import DensityMordellLangWeightedFormalNorm
import TauCeti.Data.Finsupp.Weight
import TauCeti.NumberTheory.Height.MvPolynomial

/-! # The first weighted jet of a section in different local frames -/

open Finset Finsupp Height
open scoped ENNReal

namespace GonalityDensity

variable {F σ ι : Type*} [Field F]

/-- At the first possible weighted order, multiplying a series by a local
frame factor multiplies its jet by the value of the factor at the point. -/
private theorem coeff_mul_of_lowerWeightedJets
    (w : σ → ℝ≥0∞) (hw : ∀ i, 0 < w i ∧ w i < ⊤)
    (d : σ →₀ ℕ) {f : MvPowerSeries σ F}
    (hf : ∀ b : σ →₀ ℕ, b ≤ d → b.weight w < d.weight w → MvPowerSeries.coeff b f = 0)
    (g : MvPowerSeries σ F) :
    MvPowerSeries.coeff d (g * f) =
      MvPowerSeries.constantCoeff g * MvPowerSeries.coeff d f := by
  classical
  rw [MvPowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (0,d)]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
  · rintro ⟨a,b⟩ hab hne
    have hab' : a + b = d := mem_antidiagonal.mp hab
    have ha : a ≠ 0 := by
      intro hz
      subst a
      simp only [zero_add] at hab'
      subst b
      exact hne rfl
    have haw : 0 < a.weight w := by
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ha
      rw [Finsupp.weight_apply, Finsupp.sum]
      exact lt_of_lt_of_le (by
        rw [nsmul_eq_mul]
        exact ENNReal.mul_pos (by exact_mod_cast Finsupp.mem_support_iff.mp hi) (hw i).1.ne')
        (Finset.single_le_sum (f := fun j => a j • w j) (fun _ _ => zero_le) hi)
    have hbw : b.weight w < ⊤ := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      exact ENNReal.sum_lt_top.mpr fun i _ => by
        rw [nsmul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hw i).2
    have hb : b.weight w < d.weight w := by
      rw [← hab', map_add]
      simpa only [zero_add] using ENNReal.add_lt_add_right hbw.ne haw
    have hbd : b ≤ d := hab' ▸ le_add_self
    rw [hf b hbd hb, mul_zero]
  · intro hn
    exact (hn (mem_antidiagonal.mpr (zero_add _))).elim

/-- At the first possible weighted order, multiplying a series by a local
frame factor multiplies its jet by the value of the factor at the point. -/
theorem coeff_mul_of_mem_weightedJetIdeal
    (w : σ → ℝ≥0∞) (hw : ∀ i, 0 < w i ∧ w i < ⊤)
    (d : σ →₀ ℕ) {f : MvPowerSeries σ F}
    (hf : f ∈ weightedJetIdeal w (d.weight w))
    (g : MvPowerSeries σ F) :
    MvPowerSeries.coeff d (g * f) =
      MvPowerSeries.constantCoeff g * MvPowerSeries.coeff d f :=
  coeff_mul_of_lowerWeightedJets w hw d (fun b _ => mem_weightedJetIdeal_iff.mp hf b) g

/-- The projective height of the first jet read in a finite collection of frames
equals the projective height of their transition values at the point. -/
theorem logHeight_firstWeightedJet_frames [AdmissibleAbsValues F] [Finite ι]
    (w : σ → ℝ≥0∞) (hw : ∀ i, 0 < w i ∧ w i < ⊤)
    (d : σ →₀ ℕ) {f : MvPowerSeries σ F}
    (hf : f ∈ weightedJetIdeal w (d.weight w)) (hd : MvPowerSeries.coeff d f ≠ 0)
    (g : ι → MvPowerSeries σ F) :
    Height.logHeight (fun i => MvPowerSeries.coeff d (g i * f)) =
      Height.logHeight (fun i => MvPowerSeries.constantCoeff (g i)) := by
  simp_rw [coeff_mul_of_mem_weightedJetIdeal w hw d hf]
  rw [← Height.logHeight_smul_eq_logHeight (fun i => MvPowerSeries.constantCoeff (g i)) hd]
  congr 1
  funext i
  exact mul_comm _ _


/-- Frame heights force the weighted vanishing of a section for arbitrary
positive finite weights. Leibniz terms strictly decrease the total order,
so no discreteness assumption on the weights is required. -/
theorem mem_weightedJetIdeal_of_frame_height_gap_ennreal [AdmissibleAbsValues F] [Finite ι]
    (w : σ → ℝ≥0∞) (hw : ∀ i, 0 < w i ∧ w i < ⊤) (t : ℝ≥0∞)
    (f : MvPowerSeries σ F) (g : ι → MvPowerSeries σ F)
    (hgap : ∀ d : σ →₀ ℕ, d.weight w < t →
      Height.logHeight (fun i => MvPowerSeries.coeff d (g i * f)) <
        Height.logHeight (fun i => MvPowerSeries.constantCoeff (g i))) :
    f ∈ weightedJetIdeal w t := by
  apply mem_weightedJetIdeal_iff.mpr
  have hAll (m : ℕ) (d : σ →₀ ℕ) (hd : d.degree = m) (hm : d.weight w < t) :
      MvPowerSeries.coeff d f = 0 := by
    induction m using Nat.strong_induction_on generalizing d with
    | ind m ih =>
      have hLower (b : σ →₀ ℕ) (hbd : b ≤ d) (hb : b.weight w < d.weight w) :
          MvPowerSeries.coeff b f = 0 := by
        have hne : b ≠ d := by
          intro h
          subst b
          exact (lt_irrefl _) hb
        have hDegree : b.degree < m := hd ▸ Finsupp.degree_strictMono (lt_of_le_of_ne hbd hne)
        exact ih b.degree hDegree b rfl (hb.trans hm)
      by_contra hNZ
      apply (ne_of_lt (hgap d hm))
      have hCoeff :
          (fun i => MvPowerSeries.coeff d (g i * f)) =
          MvPowerSeries.coeff d f • (fun i => MvPowerSeries.constantCoeff (g i)) := by
        funext i
        rw [coeff_mul_of_lowerWeightedJets w hw d hLower]
        exact mul_comm _ _
      rw [hCoeff, Height.logHeight_smul_eq_logHeight _ hNZ]
  exact fun d hd => hAll _ d rfl hd

private theorem weight_natCast_ennreal (w : σ → ℕ) (d : σ →₀ ℕ) :
    d.weight (fun i => (w i : ℝ≥0∞)) = (d.weight w : ℝ≥0∞) := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

/-- If the Taylor coefficient tuple in a family of frames has smaller
projective height than the transition-value tuple at every test order,
all of those coefficients of the section vanish. -/
theorem mem_weightedJetIdeal_of_frame_height_gap [AdmissibleAbsValues F] [Finite ι]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ)
    (f : MvPowerSeries σ F) (g : ι → MvPowerSeries σ F)
    (hgap : ∀ d : σ →₀ ℕ, d.weight w < n →
      Height.logHeight (fun i => MvPowerSeries.coeff d (g i * f)) <
        Height.logHeight (fun i => MvPowerSeries.constantCoeff (g i))) :
    f ∈ weightedJetIdeal (fun i => (w i : ℝ≥0∞)) n := by
  have hw' (i : σ) : 0 < (w i : ℝ≥0∞) ∧ (w i : ℝ≥0∞) < ⊤ :=
    ⟨by exact_mod_cast hw i, ENNReal.natCast_lt_top _⟩
  refine mem_weightedJetIdeal_of_frame_height_gap_ennreal _ hw' n f g fun d hd => hgap d ?_
  rwa [weight_natCast_ennreal, Nat.cast_lt] at hd

end GonalityDensity

#print axioms GonalityDensity.logHeight_firstWeightedJet_frames
#print axioms GonalityDensity.mem_weightedJetIdeal_of_frame_height_gap
#print axioms GonalityDensity.mem_weightedJetIdeal_of_frame_height_gap_ennreal
