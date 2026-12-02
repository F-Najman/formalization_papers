import Theorem12SquareConjugate
import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap

open TauCeti TauCeti.RiemannSurface CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise Manifold Topology
namespace Theorem12
noncomputable section

variable (M : ℕ) [NeZero M]
private def scale : GL(2,ℝ)⁺ := ⟨scaleGL M, val_det_scaleGL_pos⟩
private def posLift (g : SL(2, ℤ)) : GL(2,ℝ)⁺ := ⟨mapGL ℝ g, by simp⟩

private theorem projectiveLift (g : SL(2, ℤ)) :
    glPosToPSL2R (posLift g) = sl2zToPSL2R g := by
  apply congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  apply Subtype.ext
  simp [glPosToSL2R_coe_matrix, posLift]

/-- The projective real conjugation effect of changing the complex lattice by diag(M,1). -/
theorem squareConjugate_projective :
    ConjAct.toConjAct (glPosToPSL2R (scale M)) • ((Gamma1 (M^2)).map sl2zToPSL2R) =
      (gamma1Conj M (M^2)).map sl2zToPSL2R := by
  have he (g : SL(2,ℤ)) (c : ℤ) (hc : g 1 0 = M*c) :
      glPosToPSL2R (scale M) * sl2zToPSL2R g * (glPosToPSL2R (scale M))⁻¹ =
        sl2zToPSL2R (conjScale M g c hc) := by
    have H : scale M * posLift g * (scale M)⁻¹ = posLift (conjScale M g c hc) := by
      exact Subtype.ext (mapGL_conjScale g c hc)
    rw [← projectiveLift, ← projectiveLift, ← map_inv, ← map_mul, ← map_mul, H]
  ext u
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    obtain ⟨c,hc⟩ : (M : ℤ) ∣ g 1 0 :=
      (Int.natCast_dvd_natCast.mpr (dvd_pow_self M (by decide : 2 ≠ 0))).trans
        (mem_Gamma1_iff_dvd_lowerRow.mp hg).1
    exact ⟨conjScale M g c hc, conjScale_mem_gamma1Conj hg hc, (he g c hc).symm⟩
  · rintro ⟨γ,hγ,rfl⟩
    obtain ⟨g,hg,c,hc,rfl⟩ := mem_gamma1Conj_iff.mp hγ
    exact ⟨_,⟨g,hg,rfl⟩,he g c hc⟩

private abbrev H := gamma1Conj M (M^2)
private abbrev J := (H M).map sl2zToPSL2R
private abbrev P := (Gamma M).map sl2zToPSL2R
private abbrev A := (Gamma1 (M^2)).map sl2zToPSL2R

private theorem projective_relIndex (hM : 3 ≤ M) :
    (J M).relIndex (P M) = M := by
  have hneg : (-1 : SL(2,ℤ)) ∉ Gamma M := fun h ↦
    (by omega : ¬ M ≤ 2) (Nat.le_of_dvd (by decide) (neg_one_mem_Gamma_iff.mp h))
  have hneg' : (-1 : SL(2,ℤ)) ∉ H M := fun h ↦ hneg (squareConjugate_le_principal h)
  have he := Subgroup.relIndex_mul_relIndex (J M) (P M) psl2zToPSL2R.range (Subgroup.map_mono squareConjugate_le_principal)
    (Gamma M).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  change (J M).relIndex (P M) * _ = _ at he
  rw [Subgroup.relIndex_map_sl2zToPSL2R,Subgroup.relIndex_map_sl2zToPSL2R] at he
  have h := Subgroup.relIndex_mul_index (squareConjugate_le_principal (M := M))
  rw [squareConjugate_relIndex,index_eq_two_mul_index_withCenter_of_neg_one_notMem hneg,
    index_eq_two_mul_index_withCenter_of_neg_one_notMem hneg'] at h
  have hp := Subgroup.index_pos (H := (Gamma M).withCenter)
  exact Nat.eq_of_mul_eq_mul_right hp (he.trans (by nlinarith))

private abbrev squareEquiv :=
  Subgroup.CompactifiedQuotient.conjBiholomorph (squareConjugate_projective M)

private def scaleMap : FiniteHolomorphicMap (A M).CompactifiedQuotient (J M).CompactifiedQuotient where
  toFun := squareEquiv M
  holomorphic := (squareEquiv M).contMDiff.mdifferentiable (by simp)
  finite_fiber := fun y ↦ Set.Subsingleton.finite (fun x hx z hz ↦
    (squareEquiv M).injective (Eq.trans hx (Eq.symm hz)))
  nonconstant := by
    let x : (A M).CompactifiedQuotient := .ofQuotient (Quotient.mk'' UpperHalfPlane.I)
    let y : (A M).CompactifiedQuotient :=
      .ofCusp (Subgroup.cuspOrbitOfSL2Z (Gamma1 (M^2)) 1)
    exact ⟨x,y,fun h ↦ by
      have he := (squareEquiv M).injective h
      dsimp [x,y] at he
      contradiction⟩

private theorem subindex (hM : 3 ≤ M) : (J M).IsFiniteRelIndex (P M) :=
  ⟨by rw [projective_relIndex M hM]; exact NeZero.ne M⟩

private instance compactA : CompactSpace (A M).CompactifiedQuotient :=
  (Subgroup.isCofinite_map_sl2zToPSL2R (Gamma1 (M^2))).compactSpace_compactifiedQuotient
private instance compactJ : CompactSpace (J M).CompactifiedQuotient :=
  (Subgroup.isCofinite_map_sl2zToPSL2R (H M)).compactSpace_compactifiedQuotient

/-- The holomorphic cover X₁(M²) → X(M), including the points at the cusps. -/
def squareAnalyticCover (hM : 3 ≤ M) :
    FiniteHolomorphicMap (A M).CompactifiedQuotient (P M).CompactifiedQuotient :=
  let _ := subindex M hM
  (Fuchsian.compactifiedQuotientFiniteHolomorphicMap
    (Subgroup.map_mono (squareConjugate_le_principal (M := M)))).comp (scaleMap M)

theorem degree_squareAnalyticCover (hM : 3 ≤ M) :
    degree (squareAnalyticCover M hM) = M := by
  let _ := subindex M hM
  have h1 : degree (scaleMap M) = 1 :=
    degree_eq_one_of_injOn (scaleMap M) (x := .ofQuotient (Quotient.mk'' UpperHalfPlane.I))
      (t := Set.univ) Filter.univ_mem (squareEquiv M).injective.injOn
      (fun _ he ↦ (squareEquiv M).injective he)
  rw [squareAnalyticCover, degree_comp, h1,mul_one,
    Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap, Subgroup.degree_compactifiedQuotientMap]
  exact projective_relIndex M hM

#print axioms degree_squareAnalyticCover
end
end Theorem12
