import IgusaPrincipalGonalityCases

/-! # The mixed and tame infima on the selected projective modular curves -/
open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower IgusaTameComponents
open IgusaAuxiliaryCurve IgusaAuxiliaryModuli IgusaAuxiliaryCommon IgusaAllTame

namespace IgusaNormalizedGonality
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

def modularRatios (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (E : Set ℕ) : Set ℝ :=
  {r | ∃ (N : ℕ) (hN : 0 < N) (ht : ¬ p ∣ N) (e : ℕ) (_ : e ∈ E)
      (H : Subgroup (LevelGroup p e N)) (_ : diagonalSign p e N ∈ H),
      r = (gonality K (modularQuotient K p N hN ht e H).toScheme.functionField : ℝ) / H.index}

private theorem fine_sign_gonality {M N : ℕ} [NeZero M] [NeZero N] (T : Mark K p M)
    (S : Mark K p N) (hNM : N ∣ M) (he : M = N) (h4 : 4 ≤ N) :
    gonality K (quotientCurve T hNM 0 (signs p 0 N)).toScheme.functionField =
      gonality K S.base.functionField := by
  subst M
  rw [(signTameFunctionField T).gonality_eq]
  obtain ⟨c,hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) T.tame h4
  obtain ⟨d,hd⟩ := diagonal_moves_into T.tame T.fine hc T.point S.point
  exact (tameChangeFieldEquiv T S (secondDiagonal N d) hd).gonality_eq.symm

private theorem canonical_tame_ratio {M : ℕ} [NeZero M] (S : Mark K p M) (h4 : 4 ≤ M) :
    (gonality K S.base.functionField : ℝ) / principalIndex M ∈ modularRatios K p {0} := by
  have ht := (not_congr (CharP.cast_eq_zero_iff K p M)).mp S.tame
  have hM : presentationLevel p M = M := by simp [presentationLevel, show 3 ≤ M by omega]
  let : NeZero (presentationLevel p M) := ⟨by rw [hM]; exact NeZero.ne M⟩
  let T := presentationMark K p M (NeZero.pos M) ht
  let H := signs p 0 M
  refine ⟨M,NeZero.pos M,ht,0,rfl,H,Subgroup.mem_zpowers _,?_⟩
  have hx := fine_sign_gonality T S (show M ∣ presentationLevel p M by rw [hM]) hM h4
  change _ = (gonality K (quotientCurve T _ 0 H).toScheme.functionField : ℝ) / H.index
  rw [hx, show H.index = principalIndex M by simpa [H] using signs_index (p := p) (e := 0) S.fine]

private theorem canonical_witness {A N d : ℕ} [NeZero A] [NeZero d] (T : Mark K p A)
    (hNA : N ∣ A) (e : ℕ) (H : Subgroup (LevelGroup p e N)) (hH : diagonalSign p e N ∈ H)
    (hd : (d : K) ≠ 0) (h3d : 3 ≤ d)
    (hub : ∀ V : Mark K p d, 24 * gonality K V.base.functionField ≤ principalIndex d) :
    ∃ t ∈ modularRatios K p {0}, t ≤ (gonality K (quotientCurve T hNA e H).toScheme.functionField : ℝ) / H.index := by
  obtain ⟨S,hs⟩ := exists_tame_witness hd h3d hub T hNA e H hH
  let : NeZero N := ⟨fun h => by subst N; exact (NeZero.ne A) (by simpa using hNA)⟩
  let : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hD : 0 < principalIndex (A*d) := by
    have := (signs p 0 (A*d)).index_pos
    simpa [signs_index S.fine] using this
  refine ⟨_, canonical_tame_ratio S ((by decide : 4 ≤ 3*3).trans (Nat.mul_le_mul T.fine h3d)), ?_⟩
  apply (div_le_div_iff₀ (by exact_mod_cast hD) (by exact_mod_cast H.index_pos)).mpr
  rw [mul_comm _ (↑(principalIndex (A*d)) : ℝ)]
  exact_mod_cast hs

private theorem exists_canonical_tame_le {r : ℝ} (hr : r ∈ modularRatios K p Set.univ) :
    ∃ t ∈ modularRatios K p {0}, t ≤ r := by
  obtain ⟨N,hN,ht,e,_,H,hH,rfl⟩ := hr
  let : NeZero (presentationLevel p N) := ⟨by unfold presentationLevel; split_ifs <;> omega⟩
  unfold modularQuotient
  by_cases hp : p = 2
  · subst p
    have h5 : ((5 : ℕ) : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K 2 5)).mpr (by decide)
    apply canonical_witness _ _ e H hH h5 (by decide)
    exact fun V => (tame_strict_of_five_dvd V (dvd_refl 5)).le
  · have h4 : ((4 : ℕ) : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K p 4)).mpr (by
      intro h
      have hh := (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 2*2 from h)
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp (hh.elim id id)))
    apply canonical_witness _ _ e H hH h4 (by decide)
    exact fun V => IgusaAuxiliaryDescent.tame_upper_of_four_dvd V (dvd_refl 4)

/-- Remark 7.7(b), using one canonical smooth projective curve per retained level and subgroup. -/
theorem remark_7_7_b_modularQuotient :
    sInf (modularRatios K p Set.univ) = sInf (modularRatios K p {0}) := by
  have hsub : modularRatios K p {0} ⊆ modularRatios K p Set.univ := by
    rintro r ⟨N,hN,ht,e,he,H,hH,rfl⟩
    exact ⟨N,hN,ht,e,Set.mem_univ _,H,hH,rfl⟩
  have hb (E : Set ℕ) : BddBelow (modularRatios K p E) := by
    refine ⟨0, ?_⟩
    rintro r ⟨N,hN,ht,e,_,H,hH,rfl⟩
    positivity
  by_cases hn : (modularRatios K p Set.univ).Nonempty
  · obtain ⟨r, hr⟩ := hn
    obtain ⟨t, ht, _⟩ := exists_canonical_tame_le hr
    refine le_antisymm (csInf_le_csInf (hb _) ⟨t,ht⟩ hsub) ?_
    apply le_csInf ⟨r,hr⟩
    intro x hx
    obtain ⟨y,hy,hyx⟩ := exists_canonical_tame_le hx
    exact (csInf_le (hb _) hy).trans hyx
  · have h₀ : ¬ (modularRatios K p {0}).Nonempty := fun h => hn (h.mono hsub)
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.not_nonempty_iff_eq_empty.mp h₀]

/-- Every lower bound for all tame normalized gonalities is also a lower bound for all
mixed normalized gonalities. The same constant can therefore be used in every characteristic. -/
theorem lowerBounds_mixed_eq_tame :
    lowerBounds (modularRatios K p Set.univ) = lowerBounds (modularRatios K p {0}) := by
  ext c
  constructor
  · intro h r hr
    obtain ⟨N,hN,ht,e,he,H,hH,hr⟩ := hr
    exact h ⟨N,hN,ht,e,Set.mem_univ _,H,hH,hr⟩
  · intro h r hr
    obtain ⟨t,ht,hle⟩ := exists_canonical_tame_le hr
    exact (h ht).trans hle

/-- In characteristics two and three the tame level-five curve realizes the global minimum. -/
theorem one_sixtieth_isLeast (hp : p = 2 ∨ p = 3) :
    IsLeast (modularRatios K p Set.univ) (1/60 : ℝ) := by
  have ht : ¬ p ∣ 5 := by rcases hp with rfl | rfl <;> decide
  have hm : presentationLevel p 5 = 5 := by simp [presentationLevel]
  let : NeZero (presentationLevel p 5) := ⟨by rw [hm]; decide⟩
  let S : Mark K p 5 := presentationMark K p 5 (by decide) ht
  have hx := canonical_tame_ratio S (by decide)
  rw [IgusaLevelFive.base_gonality, principalIndex_five] at hx
  obtain ⟨N,hN,ht',e,_,H,hH,he⟩ := hx
  constructor
  · exact ⟨N,hN,ht',e,Set.mem_univ _,H,hH,by simpa using he⟩
  · rintro x ⟨A,hA,hpA,n,_,J,hJ,rfl⟩
    let : NeZero A := ⟨hA.ne'⟩
    let : NeZero (p^n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 60) (by exact_mod_cast J.index_pos)).mpr
    rw [one_mul,mul_comm]
    have hb := theorem_7_5 K p A hA hpA n J hJ
    have hi : J.index ≤ 60 * gonality K (modularQuotient K p A hA hpA n J).toScheme.functionField := by
      rcases hp with rfl | rfl <;> norm_num at hb <;> omega
    exact_mod_cast hi

#print axioms one_sixtieth_isLeast
#print axioms remark_7_7_b_modularQuotient
end
end IgusaNormalizedGonality
