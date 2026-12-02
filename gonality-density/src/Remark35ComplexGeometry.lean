import Theorem12SquareCongruenceCover
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Signature
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card

/-! The complex quotient maps and the level-five signature used in Remark 3.5. -/

open TauCeti TauCeti.RiemannSurface CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open MeasureTheory MulAction
open scoped MatrixGroups Pointwise Manifold ContDiff Topology ENNReal

namespace Remark35Complex
open Theorem12
noncomputable section

private abbrev H5 := (Gamma 5).map sl2zToPSL2R

private theorem index_eq_projectiveRelIndex (H : Subgroup SL(2, ℤ)) :
    modularIndex H = (H.map sl2zToPSL2R).relIndex psl2zToPSL2R.range := by
  rw [Subgroup.relIndex_map_sl2zToPSL2R, modularIndex_eq_withCenter]

/-- The projective index of the principal level-five group is 60. -/
theorem modularIndex_gammaFive : modularIndex (Gamma 5) = 60 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [principal_modularIndex_eq_card_div_two (by decide), natCard_SL_fin_two_zmod 5]
  decide

private theorem covolume_eq_index_mul (H : Subgroup SL(2, ℤ))
    [(H.map sl2zToPSL2R).IsFiniteRelIndex psl2zToPSL2R.range] :
    covolume (H.map sl2zToPSL2R) UpperHalfPlane =
      (modularIndex H : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 3) := by
  rw [covolume_eq_index_mul_covolume H.map_sl2zToPSL2R_le_range_psl2zToPSL2R,
    TauCeti.ModularGroup.covolume_psl2zToPSL2RRange, index_eq_projectiveRelIndex]
  rfl

private theorem ellipticOrbits_gammaFive : H5.ellipticOrbits = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro o
  induction o using Quotient.inductionOn' with
  | h z =>
    rw [Subgroup.quotientMk_mem_ellipticOrbits_iff, not_not, mem_freeLocus]
    apply eq_bot_iff.mpr
    intro g hg
    let j := Subgroup.inclusion (Subgroup.map_mono (Gamma_le_Gamma1 5) :
      H5 ≤ (Gamma1 5).map sl2zToPSL2R)
    have hmem : j g ∈ stabilizer ((Gamma1 5).map sl2zToPSL2R) z := by
      simpa only [j, mem_stabilizer_iff, Subgroup.smul_def, Subgroup.coe_inclusion] using hg
    rw [stabilizer_Gamma1_map_eq_bot (by decide), Subgroup.mem_bot] at hmem
    rw [Subgroup.mem_bot]
    exact Subtype.ext (congrArg (fun x : (Gamma1 5).map sl2zToPSL2R ↦ x.val) hmem)

private theorem card_cuspOrbit_gammaFive : Nat.card H5.CuspOrbit = 12 := by
  have h := mul_card_cuspOrbit_Gamma 5
  rw [← modularIndex_eq_withCenter, modularIndex_gammaFive] at h
  change 5 * Nat.card H5.CuspOrbit = 60 at h
  omega

/-- The compactified complex modular curve of level five has genus zero. -/
theorem genus_gammaFive :
    letI := (Subgroup.isCofinite_map_sl2zToPSL2R (Gamma 5)).finiteCWType_compactifiedQuotient
    RiemannSurface.genus (analyticCurve (Gamma 5)) = 0 := by
  have hf := Subgroup.isCofinite_map_sl2zToPSL2R (Gamma 5)
  have := hf.finiteCWType_compactifiedQuotient
  have h := hf.covolume_eq_two_pi_mul_signature
  rw [ellipticOrbits_gammaFive, finsum_mem_empty, add_zero, card_cuspOrbit_gammaFive,
    covolume_eq_index_mul, modularIndex_gammaFive] at h
  have he := congrArg ENNReal.toReal h
  have hpi : 0 ≤ Real.pi / 3 := by positivity
  have hnonneg : 0 ≤ 2 * Real.pi *
    (2 * (RiemannSurface.genus (analyticCurve (Gamma 5)) : ℝ) - 2 + ((12 : ℕ) : ℝ)) := by
    have hg : (0 : ℝ) ≤ RiemannSurface.genus (analyticCurve (Gamma 5)) := by positivity
    norm_num
    exact mul_nonneg (by positivity) (by linarith)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hpi,
    ENNReal.toReal_ofReal hnonneg] at he
  norm_num only [Nat.cast_ofNat] at he
  have hz : (RiemannSurface.genus (analyticCurve (Gamma 5)) : ℝ) = 0 := by
    have hc : 4 * Real.pi * (RiemannSurface.genus (analyticCurve (Gamma 5)) : ℝ) = 0 := by
      linear_combination -he
    exact (mul_eq_zero.mp hc).resolve_left (by positivity)
  exact_mod_cast hz

variable {H : Subgroup SL(2, ℤ)} {a : PSL(2, ℝ)}

/-- Any integral subgroup projectively conjugate to the principal level-five group is cofinite. -/
theorem isCofinite_conj_gammaFive
    (h : ConjAct.toConjAct a • H5 = H.map sl2zToPSL2R) :
    (H.map sl2zToPSL2R).IsCofinite := by
  rw [← h, Subgroup.isCofinite_conjAct_smul_iff]
  exact Subgroup.isCofinite_map_sl2zToPSL2R (Gamma 5)

private def realConjugator (a : GL(2, ℚ)⁺) : GL(2, ℝ)⁺ :=
  ⟨GeneralLinearGroup.map (algebraMap ℚ ℝ) a.val, by
    rw [Matrix.mem_glpos, GeneralLinearGroup.map_det, Units.coe_map]
    change (0 : ℝ) < ((a.val.det : ℚ) : ℝ)
    exact_mod_cast (Matrix.mem_glpos a.val).mp a.property⟩

private def integralRealLift (g : SL(2, ℤ)) : GL(2, ℝ)⁺ :=
  ⟨mapGL ℝ g, by simp⟩

private theorem projectiveLift (g : SL(2, ℤ)) :
    glPosToPSL2R (integralRealLift g) = sl2zToPSL2R g := by
  apply congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  apply Subtype.ext
  simp [glPosToSL2R_coe_matrix, integralRealLift]

private theorem projectiveConj_eq (a : GL(2, ℚ)⁺) {g k : SL(2, ℤ)}
    (he : a.val * mapGL ℚ g * a.val⁻¹ = mapGL ℚ k) :
    glPosToPSL2R (realConjugator a) * sl2zToPSL2R g *
      (glPosToPSL2R (realConjugator a))⁻¹ = sl2zToPSL2R k := by
  have he' : realConjugator a * integralRealLift g * (realConjugator a)⁻¹ =
      integralRealLift k := by
    apply Subtype.ext
    simpa [realConjugator, integralRealLift, map_mul, map_inv, map_mapGL] using
      congrArg (GeneralLinearGroup.map (algebraMap ℚ ℝ)) he
  rw [← projectiveLift, ← projectiveLift, ← map_inv, ← map_mul, ← map_mul, he']

/-- Rational conjugacy of integral subgroups implies conjugacy of their effective real actions. -/
theorem projectiveConj_of_ratConj (a : GL(2, ℚ)⁺) {G H : Subgroup SL(2, ℤ)}
    (h : ConjAct.toConjAct a.val • G.map (mapGL ℚ) = H.map (mapGL ℚ)) :
    ∃ b : PSL(2, ℝ), ConjAct.toConjAct b • G.map sl2zToPSL2R = H.map sl2zToPSL2R := by
  refine ⟨glPosToPSL2R (realConjugator a), ?_⟩
  ext u
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hm : a.val * mapGL ℚ g * a.val⁻¹ ∈ H.map (mapGL ℚ) := by
      rw [← h, Subgroup.mem_smul_pointwise_iff_exists]
      exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨k, hk, he⟩ := hm
    exact ⟨k, hk, (projectiveConj_eq a he.symm).symm⟩
  · rintro ⟨k, hk, rfl⟩
    have hm : mapGL ℚ k ∈ ConjAct.toConjAct a.val • G.map (mapGL ℚ) := by
      rw [h]
      exact ⟨k, hk, rfl⟩
    rw [Subgroup.mem_smul_pointwise_iff_exists] at hm
    obtain ⟨_, ⟨g, hg, rfl⟩, he⟩ := hm
    exact ⟨_, ⟨g, hg, rfl⟩, projectiveConj_eq a he⟩

/-- The projective index remains 60 for an integral conjugate of the level-five group. -/
theorem modularIndex_conj_gammaFive
    (h : ConjAct.toConjAct a • H5 = H.map sl2zToPSL2R) :
    modularIndex H = 60 := by
  let : (H.map sl2zToPSL2R).IsFiniteRelIndex psl2zToPSL2R.range :=
    ⟨((Subgroup.isCofinite_iff_isCofinite_and_finiteIndex
      H.map_sl2zToPSL2R_le_range_psl2zToPSL2R).mp (isCofinite_conj_gammaFive h)).2.index_ne_zero⟩
  have hc : covolume (H.map sl2zToPSL2R) UpperHalfPlane = covolume H5 UpperHalfPlane := by
    rw [← h]
    exact covolume_conjAct_smul H5 a
  rw [covolume_eq_index_mul H, covolume_eq_index_mul (Gamma 5), modularIndex_gammaFive] at hc
  rw [mul_comm (modularIndex H : ℝ≥0∞), mul_comm ((60 : ℕ) : ℝ≥0∞)] at hc
  have h' := (ENNReal.mul_right_inj (a := ENNReal.ofReal (Real.pi / 3))
    (by positivity) ENNReal.ofReal_ne_top).mp hc
  exact_mod_cast (show (modularIndex H : ℝ≥0∞) = (60 : ℕ) from h')

/-- The compactified complex quotient of such a conjugate has genus zero. -/
theorem genus_conj_gammaFive (h : ConjAct.toConjAct a • H5 = H.map sl2zToPSL2R) :
    letI := (isCofinite_conj_gammaFive h).finiteCWType_compactifiedQuotient
    RiemannSurface.genus (analyticCurve H) = 0 := by
  have hd := (isCofinite_conj_gammaFive h).finiteCWType_compactifiedQuotient
  have hp := (Subgroup.isCofinite_map_sl2zToPSL2R (Gamma 5)).finiteCWType_compactifiedQuotient
  have he := (Subgroup.CompactifiedQuotient.conjBiholomorph h).toHomeomorph.eulerChar_eq
  simpa only [RiemannSurface.genus, ← he] using genus_gammaFive

private theorem exists_map_conj_gammaFive_degree_one
    (h : ConjAct.toConjAct a • H5 = H.map sl2zToPSL2R) :
    ∃ f : FiniteHolomorphicMap (analyticCurve H) (OnePoint ℂ), degree f = 1 := by
  let : CompactSpace (analyticCurve H) :=
    (isCofinite_conj_gammaFive h).compactSpace_compactifiedQuotient
  apply exists_finiteHolomorphicMap_degree_eq_one_of_analyticGenus_eq_zero
  rw [analyticGenus_eq_genus, genus_conj_gammaFive h]

/-- Every integral, positive rational conjugate of Γ(5) has index 60 and its complex modular
curve is biholomorphic to the Riemann sphere. -/
theorem index_and_sphere_of_ratConj_gammaFive (a : GL(2, ℚ)⁺)
    (h : ConjAct.toConjAct a.val • (Gamma 5).map (mapGL ℚ) = H.map (mapGL ℚ)) :
    modularIndex H = 60 ∧ Nonempty (analyticCurve H ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  obtain ⟨_, hb⟩ := projectiveConj_of_ratConj a h
  let : CompactSpace (analyticCurve H) :=
    (isCofinite_conj_gammaFive hb).compactSpace_compactifiedQuotient
  obtain ⟨f, hf⟩ := exists_map_conj_gammaFive_degree_one hb
  exact ⟨modularIndex_conj_gammaFive hb, ⟨biholomorphOfDegreeEqOne f hf⟩⟩

private theorem finite_relIndex_of_level {N : ℕ} [NeZero N] {Γ H : Subgroup SL(2, ℤ)}
    (hΓ : Gamma N ≤ Γ) :
    (Γ.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) := by
  let : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  exact Subgroup.isFiniteRelIndex_of_le_right _ H.map_sl2zToPSL2R_le_range_psl2zToPSL2R

/-- The quotient map to an integral conjugate of the level-five curve has degree DΓ / 60. -/
theorem degree_quotient_conj_gammaFive {N : ℕ} [NeZero N] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Gamma N ≤ Γ) (hle : Γ ≤ H)
    (h : ConjAct.toConjAct a • H5 = H.map sl2zToPSL2R) :
    letI := finite_relIndex_of_level (H := H) hΓ
    degree (Fuchsian.compactifiedQuotientFiniteHolomorphicMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) * 60 =
      modularIndex Γ := by
  let := finite_relIndex_of_level (H := H) hΓ
  let : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  have hi := Subgroup.relIndex_mul_relIndex (Γ.map sl2zToPSL2R) (H.map sl2zToPSL2R)
    psl2zToPSL2R.range (Subgroup.map_mono (f := sl2zToPSL2R) hle) H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [← index_eq_projectiveRelIndex H, ← index_eq_projectiveRelIndex Γ,
    modularIndex_conj_gammaFive h] at hi
  rw [Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap, Subgroup.degree_compactifiedQuotientMap]
  exact hi

/-- The complex upper bound in Remark 3.5 is realized by a map of degree DΓ / 60. -/
theorem exists_map_degree_div_sixty {N : ℕ} [NeZero N] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Gamma N ≤ Γ) (hle : Γ ≤ H)
    (h : ConjAct.toConjAct a • H5 = H.map sl2zToPSL2R) :
    ∃ f : FiniteHolomorphicMap (analyticCurve Γ) (OnePoint ℂ), degree f * 60 = modularIndex Γ := by
  let := finite_relIndex_of_level (H := H) hΓ
  let : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  let : CompactSpace (analyticCurve Γ) :=
    (Subgroup.isCofinite_map_sl2zToPSL2R Γ).compactSpace_compactifiedQuotient
  obtain ⟨f, hf⟩ := exists_map_conj_gammaFive_degree_one h
  refine ⟨f.comp (Fuchsian.compactifiedQuotientFiniteHolomorphicMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)), ?_⟩
  rw [degree_comp, hf, one_mul]
  exact degree_quotient_conj_gammaFive hΓ hle h

#print axioms projectiveConj_of_ratConj
#print axioms modularIndex_gammaFive
#print axioms genus_gammaFive
#print axioms index_and_sphere_of_ratConj_gammaFive
#print axioms modularIndex_conj_gammaFive
#print axioms genus_conj_gammaFive
#print axioms degree_quotient_conj_gammaFive
#print axioms exists_map_degree_div_sixty

end
end Remark35Complex
