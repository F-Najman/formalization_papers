import IgusaOrdinaryDiamondMark
import IgusaOrdinaryPointDVR
import IgusaEllipticDiamond

/-! # The strict pure Igusa quotient bound of Remark 7.7(d) -/
open TauCeti AlgebraicGeometry CategoryTheory IsLocalRing
open IgusaGonality IgusaMarkedTower IgusaAllTame IgusaAuxiliaryCurve IgusaSchweizer
open IgusaEllipticDiamond IgusaAuxiliaryOrdinary
open scoped MatrixGroups
noncomputable section
namespace IgusaMarkedTower.Mark
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M)

/-- The elliptic automorphism above ordinary j = 1728 supplies an additional
fixed place on every fine marked component in characteristic 1 modulo 4. -/
theorem hasOrdinaryDiamond (hM : 4 ≤ M) (hp : p % 4 = 1) : T.HasOrdinaryDiamond := by
  have hp' : 2 < p := by have := (Fact.out : p.Prime).two_le; omega
  have h₂ : (2 : K) ≠ 0 := by
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp') ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using hz))
  let := model_isElliptic h₂
  let W := IgusaEllipticDiamond.model K
  have hW : W.IsOrdinary p := model_ordinary hp h₂
  obtain ⟨α,hα⟩ := T.exists_equation_mark_on_component hM W
  obtain ⟨u,t,a,hu,ha,hb⟩ := fixed_fine_first_point T hp h₂ α hα
  let := IgusaOrdinaryPointDVR.stalk_isDiscreteValuationRing_of_ordinary_projection T 0
    (geometricOrdinary_of_ordinary W hW) α hα a hb
  exact T.hasOrdinaryDiamond_of_square_neg hp' W hW α hα u hu t a ha hb
end IgusaMarkedTower.Mark

namespace IgusaPoonen
variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]

/-- Every sign-containing pure Igusa quotient, at every prime and exponent,
has gonality strictly greater than its modular index divided by twelve. -/
theorem pureIgusa_gonality_bound (e : ℕ) (H : Subgroup (LevelGroup p e 1)) (hH : diagonalSign p e 1 ∈ H) :
    H.index < 12 * pureQuotientGonality K p e H := by
  by_cases hp : p = 2
  · subst p
    exact pureIgusa_gonality_bound_binary K e H hH
  have hp' : 2 < p := by have := (Fact.out : p.Prime).two_le; omega
  by_cases hm : p % 24 = 1
  · have hM := four_le_presentationLevel_of_small (p := p) (by decide : 1 ≤ 2)
    let _ : NeZero (presentationLevel p 1) := ⟨by omega⟩
    let T := purePresentation K p
    have h := T.first_pure_strict_of_ordinary_diamond hp' (T.hasOrdinaryDiamond hM (by omega))
    change p-1 < 24 * gonality K ((purePresentation K p).pureField 0) at h
    rw [← pureGonality_eq K p 0] at h
    have hd := twice_pureSigns_index (p := p) (e := 1) (by simpa using hp')
    have hd' : 2 * (signs p 1 1).index = p-1 := hd.trans (by simp [Nat.totient_prime (Fact.out : p.Prime)])
    change p-1 < 24 * pureGonality K p 1 at h
    exact pureIgusa_gonality_bound_of_first K hp' (by omega) e H hH
  · exact pureIgusa_gonality_bound_of_mod_ne_one K hp' hm e H hH

#print axioms IgusaMarkedTower.Mark.hasOrdinaryDiamond
#print axioms pureIgusa_gonality_bound
end IgusaPoonen
end
