import IgusaNormalizedQuotientGonality
import IgusaRefinedQuotient
import IgusaTameRefinementGonality
/-! # Tame witnesses for the normalized gonality in Remark 7.7(b) -/
open AlgebraicGeometry CategoryTheory TauCeti
open IgusaGonality IgusaMarkedTower IgusaAuxiliaryModuli IgusaAuxiliaryCurve
namespace IgusaNormalizedGonality
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Every mixed-level quotient has a full tame curve with at most its
gonality divided by index, once one tame level satisfies the upper bound. -/
theorem exists_tame_witness {d A N : ℕ} [NeZero d] [NeZero A]
    (hd : (d : K) ≠ 0) (h3d : 3 ≤ d)
    (hub : ∀ V : Mark K p d, 24 * gonality K V.base.functionField ≤ principalIndex d)
    (T : Mark K p A) (hNA : N ∣ A) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hH : diagonalSign p e N ∈ H) :
    ∃ S : Mark K p (A*d),
      gonality K S.base.functionField * H.index ≤
        principalIndex (A*d) * gonality K (quotientCurve T hNA e H).toScheme.functionField := by
  have ha : A ∣ A*d := dvd_mul_right _ _
  have hb : d ∣ A*d := dvd_mul_left _ _
  have ht : ((A*d : ℕ) : K) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero T.tame hd
  have hm := Nat.le_of_dvd (Nat.mul_pos (NeZero.pos A) (NeZero.pos d)) ha
  obtain ⟨S,hS⟩ := IgusaAuxiliaryCommon.exists_reduceMark_eq T ha ht (T.fine.trans hm)
  have he := refinement_gonality S ha T.tame T.fine hNA e H
  rw [hS] at he
  have hbase := IgusaAuxiliaryDescent.tame_upper_of_refinement S hb hd h3d
    (hub (reduceMark S hb hd h3d))
  refine ⟨S, ?_⟩
  rw [he]
  exact (IgusaAllTame.presentation_quotient_bounds S (hNA.trans ha) e H hbase).2 hH

/-- At odd p the single tame level four suffices for every mixed quotient,
even when the originally retained tame level is prime to four. -/
theorem exists_tame_witness_odd {A N : ℕ} [NeZero A] (hp : p ≠ 2)
    (T : Mark K p A) (hNA : N ∣ A) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hH : diagonalSign p e N ∈ H) :
    ∃ S : Mark K p (A*4),
      gonality K S.base.functionField * H.index ≤
        principalIndex (A*4) * gonality K (quotientCurve T hNA e H).toScheme.functionField := by
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff K p 2).mp hz))
  have h4 : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; norm_num
  exact exists_tame_witness (d := 4) (by exact_mod_cast h4) (by decide)
    (fun V => IgusaAuxiliaryDescent.tame_upper_of_four_dvd V (dvd_refl 4)) T hNA e H hH

/-- Ratios for geometric Poonen curves with arbitrary marked fine
presentations; setting the allowed exponent set to {0} selects tame quotients. -/
def ratios (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (E : Set ℕ) : Set ℝ :=
  {r | ∃ (A N : ℕ) (_ : NeZero A) (T : Mark K p A) (hNA : N ∣ A) (e : ℕ) (_ : e ∈ E)
      (H : Subgroup (LevelGroup p e N)) (_ : diagonalSign p e N ∈ H),
      r = (gonality K (quotientCurve T hNA e H).toScheme.functionField : ℝ) / H.index}

private theorem ratios_bddBelow (E : Set ℕ) : BddBelow (ratios K p E) := by
  refine ⟨0, ?_⟩
  rintro r ⟨A,N,i,T,hNA,e,he,H,hH,rfl⟩
  positivity

private theorem tame_ratios_subset : ratios K p {0} ⊆ ratios K p Set.univ := by
  rintro r ⟨A,N,i,T,hNA,e,he,H,hH,rfl⟩
  exact ⟨A,N,i,T,hNA,e,Set.mem_univ _,H,hH,rfl⟩

private theorem exists_tame_ratio_le {d : ℕ} [NeZero d]
    (hd : (d : K) ≠ 0) (h3d : 3 ≤ d)
    (hub : ∀ V : Mark K p d, 24 * gonality K V.base.functionField ≤ principalIndex d)
    {r : ℝ} (hr : r ∈ ratios K p Set.univ) : ∃ t ∈ ratios K p {0}, t ≤ r := by
  obtain ⟨A,N,i,T,hNA,e,_,H,hH,rfl⟩ := hr
  let : NeZero N := ⟨fun h => by subst N; exact (NeZero.ne A) (by simpa using hNA)⟩
  let : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨S,hS⟩ := exists_tame_witness hd h3d hub T hNA e H hH
  let D := principalIndex (A*d)
  let J := signs p 0 (A*d)
  have hj : J.index = D := by simpa [J,D] using signs_index (p := p) (e := 0) S.fine
  have hD : 0 < D := hj ▸ J.index_pos
  refine ⟨(gonality K S.base.functionField : ℝ) / D, ?_, ?_⟩
  · refine ⟨A*d,A*d,inferInstance,S,dvd_refl _,0,rfl,J,Subgroup.mem_zpowers _,?_⟩
    rw [hj, (signTameFunctionField S).gonality_eq]
  · apply (div_le_div_iff₀ (by exact_mod_cast hD) (by exact_mod_cast H.index_pos)).mpr
    rw [mul_comm _ (↑D : ℝ)]
    exact_mod_cast hS

/-- Remark 7.7(b): a single suitable tame level suffices to identify the two
real infima, including quotients at the retained levels one and two. -/
theorem infimum_eq_tame_of_level {d : ℕ} [NeZero d]
    (hd : (d : K) ≠ 0) (h3d : 3 ≤ d)
    (hub : ∀ V : Mark K p d, 24 * gonality K V.base.functionField ≤ principalIndex d) :
    sInf (ratios K p Set.univ) = sInf (ratios K p {0}) := by
  have witness := fun {r : ℝ} (hr : r ∈ ratios K p Set.univ) =>
    exists_tame_ratio_le hd h3d hub hr
  by_cases hn : (ratios K p Set.univ).Nonempty
  · obtain ⟨r, hr⟩ := hn
    obtain ⟨t, ht, _⟩ := witness hr
    refine le_antisymm (csInf_le_csInf (ratios_bddBelow _) ⟨t,ht⟩ tame_ratios_subset) ?_
    apply le_csInf ⟨r,hr⟩
    intro x hx
    obtain ⟨y,hy,hyx⟩ := witness hx
    exact (csInf_le (ratios_bddBelow _) hy).trans hyx
  · have h₀ : ¬ (ratios K p {0}).Nonempty := fun h => hn (h.mono tame_ratios_subset)
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.not_nonempty_iff_eq_empty.mp h₀]

/-- Equality of the mixed and tame infima in every odd prime characteristic. -/
theorem remark_7_7_b_odd (hp : p ≠ 2) :
    sInf (ratios K p Set.univ) = sInf (ratios K p {0}) := by
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff K p 2).mp hz))
  have h4 : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; norm_num
  exact infimum_eq_tame_of_level (d := 4) (by exact_mod_cast h4) (by decide)
    (fun V => IgusaAuxiliaryDescent.tame_upper_of_four_dvd V (dvd_refl 4))

#print axioms remark_7_7_b_odd
#print axioms exists_tame_witness_odd
end
end IgusaNormalizedGonality
