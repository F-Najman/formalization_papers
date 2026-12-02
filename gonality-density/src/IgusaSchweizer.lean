import IgusaAllTameProjectiveJ
import IgusaPrincipalSignQuotient

/-! # The pure Igusa tower and the Schweizer gonality recurrence -/

open AlgebraicGeometry CategoryTheory TauCeti
open TauCeti.AlgebraicGeometry
open IgusaGonality IgusaMarkedTower IgusaAllTame IgusaAuxiliaryCurve IgusaModularDegree
open scoped MatrixGroups IntermediateField

namespace IgusaSchweizer
noncomputable section

private local instance levelOneSLSubsingleton : Subsingleton SL(2, ZMod 1) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-- At pure level, the sign has order two as soon as the Igusa level exceeds two. -/
theorem twice_pureSigns_index {p e : ℕ} (h : 2 < p^e) :
    2 * (signs p e 1).index = (p^e).totient := by
  let : NeZero (p^e) := ⟨by omega⟩
  have hc : Nat.card (LevelGroup p e 1) = (p^e).totient := by
    rw [Nat.card_prod, show Nat.card SL(2, ZMod 1) = 1 from Nat.card_unique, mul_one,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have ho : orderOf (diagonalSign p e 1) = 2 := by
    apply orderOf_eq_prime
    · ext <;> simp [diagonalSign, sq]
    · intro he
      have hn : (-1 : ZMod (p^e)) = 1 := by
        simpa using congrArg (fun x : LevelGroup p e 1 => (x.1 : ZMod (p^e))) he
      rcases ZMod.neg_one_eq_one_iff.mp hn with hh | hh <;> omega
  rw [← hc, ← (signs p e 1).card_mul_index, signs, Nat.card_zpowers, ho]

end
end IgusaSchweizer

namespace IgusaMarkedTower.Mark
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M)

/-- Stability of the marked component under determinant-one tame basis changes. -/
abbrev stable := Theorem12.tameComponent_stable T
private abbrev pulledSigns (n : ℕ) :=
  (signs p (n+1) 1).comap (tameReduction p (n+1) (one_dvd M))
/-- The pure Igusa function field inside the chosen fine primitive field. -/
abbrev pureField (n : ℕ) := T.jointFixed T.stable n (pulledSigns (p := p) (M := M) n)

include T in
omit [IsAlgClosed K] [CharP K p] in
private theorem principalIndex_positive : 0 < principalIndex M := by
  have h := (signs p 0 M).index_pos
  simpa [signs_index T.fine] using h

/-- The index of the pure field within the fine primitive field. -/
theorem pureField_finrank (n : ℕ) (hn : 2 < p^(n+1)) :
    Module.finrank (T.pureField n) (T.positive n).functionField = 2 * principalIndex M := by
  let : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let J := pulledSigns (p := p) (M := M) n
  let ρ := T.jointFieldAction T.stable n
  have hJ : diagonalSign p (n+1) M ∈ J :=
    (diagonalSign_mem_comap_tameReduction (one_dvd M) _).mpr (Subgroup.mem_zpowers _)
  have hk : ρ.ker ≤ J := (T.joint_kernel n) ▸ (Subgroup.zpowers_le.mpr hJ)
  have hc : Nat.card ρ.ker = 2 := by
    dsimp only [ρ]
    rw [T.joint_kernel n, signs_card T]
  have hd := fixedField_degree_mul_index ρ J hk hc
    (card_igusa_level_group (p := p) (e := n+1) (Fact.out : p.Prime) T.fine)
  change Module.finrank (T.pureField n) (T.positive n).functionField * J.index = _ at hd
  have hidx : 2 * J.index = (p^(n+1)).totient := by
    dsimp only [J, pulledSigns]
    rw [tameReduction_index_comap]
    exact IgusaSchweizer.twice_pureSigns_index hn
  apply Nat.eq_of_mul_eq_mul_right (show 0 < J.index from J.index_pos)
  rw [hd, ← hidx]
  ring

/-- Membership in the pure field is equivalent to invariance under the tame basis action. -/
theorem mem_pureField_iff (n : ℕ) (x : (T.positive n).functionField) :
    x ∈ T.pureField n ↔ ∀ s : SL(2, ZMod M), T.jointFieldAction T.stable n (1,s) x = x := by
  let : Subsingleton SL(2, ZMod 1) := IgusaSchweizer.levelOneSLSubsingleton
  rw [pureField, Mark.jointFixed, IntermediateField.mem_fixedField_iff]
  constructor
  · intro hx s
    apply hx
    refine ⟨(1,s), ?_, rfl⟩
    change tameReduction p (n+1) (one_dvd M) (1,s) ∈ signs p (n+1) 1
    rw [show tameReduction p (n+1) (one_dvd M) (1,s) = 1 from
      Prod.ext rfl (Subsingleton.elim _ _)]
    exact Subgroup.one_mem _
  · intro hx
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ, (diagonalSign p (n+1) 1)^a =
        tameReduction p (n+1) (one_dvd M) g := hg
    let d := (diagonalSign p (n+1) M)^a
    have hg₁ : d.1 = g.1 := by
      have hh := congrArg (fun v : LevelGroup p (n+1) 1 => v.1) ha
      change ((diagonalSign p (n+1) 1)^a).1 = g.1 at hh
      calc
        d.1 = (-1 : (ZMod (p^(n+1)))ˣ)^a :=
          map_zpow (MonoidHom.fst _ _) (diagonalSign p (n+1) M) a
        _ = ((diagonalSign p (n+1) 1)^a).1 :=
          (map_zpow (MonoidHom.fst _ _) (diagonalSign p (n+1) 1) a).symm
        _ = g.1 := hh
    have he : g = (1,(g * d⁻¹).2) * d := by
      conv_lhs => rw [← show (g * d⁻¹) * d = g by simp]
      congr 1
      exact Prod.ext (by simp [hg₁]) rfl
    have hd : T.jointFieldAction T.stable n d = 1 := by
      rw [show d = _ ^ a from rfl, map_zpow, T.jointFieldAction_sign, one_zpow]
    conv_lhs => rw [he, map_mul, hd, mul_one]
    exact hx _

private abbrev fineForget (n : ℕ) := (T.forget n).functionFieldAlgHom K

theorem tame_forget (n : ℕ) (s : SL(2, ZMod M)) (x : (T.positive n).functionField) :
    T.jointFieldAction T.stable (n+1) (1,s) (T.fineForget n x) =
      T.fineForget n (T.jointFieldAction T.stable n (1,s) x) := by
  let E := (IgusaFullLevelUniversal.componentFamily K M T.tame T.fine T.point).curve
  let c := IgusaFullLevelUniversal.componentChar K M T.tame T.fine T.point p
  let f := IgusaTameAction.componentFamilyMap T.tame T.fine T.point T.stable s
  let P : IgusaPrimitiveChart.FamilyPullback E E _ := ⟨f.total, f.isPullback, f.zero_total⟩
  have hmap (i : ℕ) : (T.jointIso T.stable i (1,s)).hom =
      IgusaChartAction.primitiveProjection P p c i := by
    have hunit := congrArg
      (fun a : Aut (IgusaChartAction.residualOver E p c i) => a.asIso.hom.left)
      (map_one (IgusaChartAction.residualUnits E p c i))
    unfold Mark.jointIso Mark.jointMap
    simp only [inv_one] at *
    change (IgusaChartAction.residualUnit E p c i 1).left ≫ _ = _
    change (IgusaChartAction.residualUnit E p c i 1).left = 𝟙 _ at hunit
    rw [hunit, Category.id_comp]
    rfl
  change ((T.jointIso T.stable (n+1) (1,s)).hom.functionFieldMap)
      ((T.forget n).functionFieldMap x) =
    (T.forget n).functionFieldMap ((T.jointIso T.stable n (1,s)).hom.functionFieldMap x)
  have hw : (T.jointIso T.stable (n+1) (1,s)).hom ≫ T.forget n =
      T.forget n ≫ (T.jointIso T.stable n (1,s)).hom := by
    rw [hmap, hmap]
    exact IgusaChartAction.primitiveProjection_forget P p c n
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
    ← Scheme.Hom.functionFieldMap_comp]
  simp only [hw]

/-- The primitive Verschiebung pullback restricted to the pure Igusa fields. -/
def pureForget (n : ℕ) : T.pureField n →ₐ[K] T.pureField (n+1) :=
  ((T.fineForget n).comp (T.pureField n).val).codRestrict (T.pureField (n+1)).toSubalgebra
    (by intro x; exact (T.mem_pureField_iff (n+1) _).mpr
          (fun s => (T.tame_forget n s x).trans
            (congrArg (T.fineForget n) ((T.mem_pureField_iff n x).mp x.2 s))))

private theorem mem_pureForget_iff (n : ℕ) (x : T.pureField (n+1)) :
    x ∈ Set.range (T.pureForget n) ↔ x.val ∈ Set.range (T.fineForget n) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · rintro ⟨y, hy⟩
    have h : y ∈ T.pureField n := (T.mem_pureField_iff n y).mpr fun s => by
      apply (T.fineForget n).injective
      change T.fineForget n (T.jointFieldAction T.stable n (1,s) y) = T.fineForget n y
      rw [← T.tame_forget n s y, hy]
      exact (T.mem_pureField_iff (n+1) x).mp x.2 s
    exact ⟨⟨y,h⟩, Subtype.ext hy⟩

private theorem fineForget_finrank (n : ℕ) :
    Module.finrank (T.fineForget n).fieldRange (T.positive (n+1)).functionField = p :=
  (T.stepQuotient n).1

/-- The pure invariant field is a function field of one variable. -/
theorem pureField_isFunctionField (n : ℕ) : IsFunctionField K (T.pureField n) := by
  let F := quotientField T (one_dvd M) (n+1) (signs p (n+1) 1)
  exact F.isFunctionField

/-- The pure forgetful field embedding has degree p when both levels exceed two. -/
theorem pureForget_finrank (n : ℕ) (hn : 2 < p^(n+1)) :
    Module.finrank (T.pureForget n).fieldRange (T.pureField (n+1)) = p := by
  have hn' : 2 < p^(n+1+1) := hn.trans_le
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
  obtain ⟨x, _, hx⟩ := exists_finrank_adjoin_eq_gonality (T.pureField_isFunctionField n)
  have h := degree_pullback (T.fineForget n) ((T.pureField n).val x)
  have h₀ := degree_pullback (T.pureField n).val x
  have h₁ := degree_pullback (T.pureField (n+1)).val (T.pureForget n x)
  have h₂ := degree_pullback (T.pureForget n) x
  rw [IntermediateField.fieldRange_val, T.pureField_finrank n hn] at h₀
  rw [IntermediateField.fieldRange_val, T.pureField_finrank (n+1) hn'] at h₁
  rw [h₂] at h₁
  rw [show (T.pureField (n+1)).val (T.pureForget n x) = T.fineForget n ((T.pureField n).val x) from rfl,
    h, h₀, T.fineForget_finrank, hx] at h₁
  have hpos : 0 < gonality K (T.pureField n) * (2 * principalIndex M) :=
    Nat.mul_pos (gonality_pos (T.pureField_isFunctionField n))
      (Nat.mul_pos (by decide) T.principalIndex_positive)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    _ = (gonality K (T.pureField n) * Module.finrank (T.pureForget n).fieldRange
        (T.pureField (n+1))) * (2 * principalIndex M) := by ring
    _ = _ := h₁.symm

omit [IsAlgClosed K] in
private theorem gonality_le_of_embed {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L]
    (j : F →ₐ[K] L) (hF : IsFunctionField K F) :
    gonality K L ≤ Module.finrank j.fieldRange L * gonality K F := by
  obtain ⟨x, hx, hd⟩ := exists_finrank_adjoin_eq_gonality hF
  exact (gonality_le_finrank_adjoin ((not_congr (isAlgebraic_algHom_iff j j.injective)).mpr hx)).trans_eq (by
    rw [degree_pullback j, hd, mul_comm])

private theorem pureField_gonality_le_step (n : ℕ) (hn : 2 < p^(n+1)) :
    gonality K (T.pureField (n+1)) ≤ p * gonality K (T.pureField n) :=
  (gonality_le_of_embed (T.pureForget n) (T.pureField_isFunctionField n)).trans_eq
    (congrArg (· * gonality K (T.pureField n)) (T.pureForget_finrank n hn))

/-- The descended j-invariant on the positive pure field. -/
def pureInvariantJ (n : ℕ) : T.pureField n :=
  invariantJ T (one_dvd M) (n+1) (signs p (n+1) 1)

/-- The pure transition pulls the j-invariant back to the same elliptic invariant. -/
theorem pureForget_invariantJ (n : ℕ) :
    T.pureForget n (T.pureInvariantJ n) = T.pureInvariantJ (n+1) := by
  apply Subtype.ext
  change (T.forget n).functionFieldMap ((T.projection n).functionFieldMap (tameJ T)) =
    (T.projection (n+1)).functionFieldMap (tameJ T)
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp]
  simp only [T.forget_projection]

set_option maxHeartbeats 850000 in
private theorem pureField_dichotomy (n : ℕ) (hn : 2 < p^(n+1)) :
    gonality K (T.pureField (n+1)) = p * gonality K (T.pureField n) ∨
      (p-1) * p^(2*(n+1)) ≤ 48 * gonality K (T.pureField (n+1)) := by
  obtain ⟨z, hzt, hzg⟩ := exists_finrank_adjoin_eq_gonality (T.pureField_isFunctionField (n+1))
  have hd := T.pureForget_finrank n hn
  by_cases hz : z ∈ Set.range (T.pureForget n)
  · left
    obtain ⟨w, rfl⟩ := hz
    refine le_antisymm ?_ ?_
    · simpa only [hd] using gonality_le_of_embed (T.pureForget n) (T.pureField_isFunctionField n)
    · rw [← hzg, degree_pullback, hd, mul_comm]
      exact Nat.mul_le_mul_right _ (gonality_le_finrank_adjoin
        ((not_congr (isAlgebraic_algHom_iff (T.pureForget n) (T.pureForget n).injective)).mp hzt))
  · right
    have hf := IgusaAllTame.lemma_7_3 T (n+1) z.val (by
      exact fun he => hz ((T.mem_pureForget_iff n z).mpr he))
    have hj := degree_pullback (T.pureField (n+1)).val z
    have hn' : 2 < p^(n+1+1) := hn.trans_le
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
    rw [IntermediateField.fieldRange_val, T.pureField_finrank (n+1) hn', hzg] at hj
    have hj' : Module.finrank K⟮z.val⟯ (T.positive (n+1)).functionField =
        gonality K (T.pureField (n+1)) * (2 * principalIndex M) := hj
    rw [hj'] at hf
    apply Nat.le_of_mul_le_mul_right _ T.principalIndex_positive
    convert hf using 1 <;> ring

end
end IgusaMarkedTower.Mark

namespace IgusaSchweizer
noncomputable section

variable (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]

private local instance presentationNeZero : NeZero (presentationLevel p 1) :=
  ⟨by unfold presentationLevel; split_ifs <;> omega⟩

/-- The project's smooth projective pure Igusa curve. -/
abbrev pureIgusaCurve (e : ℕ) :=
  modularQuotient K p 1 (by decide) (Nat.not_dvd_of_pos_of_lt (by decide) (Fact.out : p.Prime).one_lt)
    e (signs p e 1)

abbrev pureGonality (e : ℕ) := gonality K (pureIgusaCurve K p e).toScheme.functionField

/-- The canonical fine presentation used for retained level one. -/
abbrev purePresentation := presentationMark K p 1 (by decide)
  (Nat.not_dvd_of_pos_of_lt (by decide) (Fact.out : p.Prime).one_lt)

/-- The proper curve has the pure invariant field as its function field. -/
def pureIgusaFunctionFieldEquiv (n : ℕ) :
    (pureIgusaCurve K p (n+1)).toScheme.functionField ≃ₐ[K] (purePresentation K p).pureField n :=
  quotientCurveFunctionField (purePresentation K p) (one_dvd _) (n+1) (signs p (n+1) 1)

/-- Gonality calculated in the pure invariant field of the chosen fine presentation. -/
theorem pureGonality_eq (n : ℕ) : pureGonality K p (n+1) =
    gonality K ((purePresentation K p).pureField n) :=
  (pureIgusaFunctionFieldEquiv K p n).gonality_eq

/-- A gonal function on the pure Igusa curve either descends one level or satisfies
the lower bound from Lemma 7.3 after pullback to a fine tame level. -/
theorem pureIgusa_gonality_dichotomy (n : ℕ) (hn : 2 < p^(n+1)) :
    pureGonality K p (n+2) = p * pureGonality K p (n+1) ∨
      (p-1) * p^(2*(n+1)) ≤ 48 * pureGonality K p (n+2) := by
  simp only [show n+2 = (n+1)+1 by rfl, pureGonality_eq]
  exact Mark.pureField_dichotomy _ n hn

/-- The j-map gives the upper bound by the index of the pure sign subgroup. -/
theorem pureGonality_le_index (e : ℕ) : pureGonality K p e ≤ (signs p e 1).index := by
  have hs : diagonalSign p e 1 ∈ signs p e 1 := Subgroup.mem_zpowers _
  have ht := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) (Fact.out : p.Prime).one_lt
  exact (gonality_le_finrank_adjoin (modularJ_transcendental K p 1 (by decide) ht e _ hs)).trans_eq
    (modularJ_degree K p 1 (by decide) ht e _ hs)

/-- The degree-p forgetful map bounds the next gonality from above. -/
theorem pureIgusa_gonality_le_step (n : ℕ) (hn : 2 < p^(n+1)) :
    pureGonality K p (n+2) ≤ p * pureGonality K p (n+1) := by
  simp only [show n+2 = (n+1)+1 by rfl, pureGonality_eq]
  exact Mark.pureField_gonality_le_step _ n hn

/-- The recurrence holds if every gonal function of degree strictly below
the upper bound from the preceding level must descend. -/
theorem pureIgusa_gonality_recurrence_of_preceding_bound (n : ℕ) (hn : 2 < p^(n+1))
    (h : 48 * (p * pureGonality K p (n+1) - 1) < (p-1) * p^(2*(n+1))) :
    pureGonality K p (n+2) = p * pureGonality K p (n+1) := by
  refine le_antisymm (pureIgusa_gonality_le_step K p n hn) ?_
  rcases pureIgusa_gonality_dichotomy K p n hn with he | hb
  · exact he.ge
  · by_contra! hlt
    exact (not_lt_of_ge (hb.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hlt)))) h

/-- The recurrence holds whenever the preceding Igusa level exceeds 24. -/
theorem pureIgusa_gonality_recurrence_of_large (n : ℕ) (hn : 24 < p^(n+1)) :
    pureGonality K p (n+2) = p * pureGonality K p (n+1) := by
  have hp := (Fact.out : p.Prime)
  have hnext : 2 < p^(n+2) := (show 2 < p^(n+1) by omega).trans_le
    (Nat.pow_le_pow_right hp.pos (by omega))
  refine (pureIgusa_gonality_dichotomy K p n (by omega)).resolve_right fun h => ?_
  have hgon := Nat.mul_le_mul_left 48 (pureGonality_le_index K p (n+2))
  have hidx := twice_pureSigns_index hnext
  rw [show n+2 = (n+1)+1 by rfl, Nat.totient_prime_pow_succ hp] at hidx
  have hlt : 48 * (signs p (n+2) 1).index < (p-1) * p^(2*(n+1)) := by
    calc
      _ = 24 * ((p-1) * p^(n+1)) := by
        rw [show 48 * _ = 24 * (2 * (signs p (n+2) 1).index) by ring, hidx]; ring
      _ < p^(n+1) * ((p-1) * p^(n+1)) :=
        Nat.mul_lt_mul_of_pos_right hn (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _))
      _ = _ := by rw [two_mul, pow_add]; ring
  exact (not_lt_of_ge (h.trans hgon)) hlt

set_option maxHeartbeats 850000 in
/-- Schweizer's indexing by the upper exponent. Apart from the four exceptions
in the cited theorem, the bound proved here leaves nine explicit upper levels. -/
theorem pureIgusa_gonality_recurrence (e : ℕ) (he : 2 ≤ e)
    (hexceptions : p^e ∉ ({4, 8, 9, 25} : Finset ℕ))
    (hsmall : p^e ∉ ({16, 27, 32, 49, 121, 169, 289, 361, 529} : Finset ℕ)) :
    pureGonality K p e = p * pureGonality K p (e-1) := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n+2 := ⟨e-2, by omega⟩
  rw [show n+2-1 = n+1 by omega]
  apply pureIgusa_gonality_recurrence_of_large
  by_contra! h
  have hp : p.Prime := Fact.out
  have hl := hp.two_le
  have hu : p ≤ 24 := (Nat.le_self_pow (by omega) _).trans h
  have hn : n < 4 := by
    by_contra! hlarge
    have H := (Nat.pow_le_pow_left hl 5).trans (Nat.pow_le_pow_right hp.pos (by omega : 5 ≤ n+1))
    norm_num at H
    omega
  interval_cases p <;> interval_cases n <;> norm_num at hp <;> norm_num at h <;>
    norm_num at hexceptions <;> norm_num at hsmall

/-- For primes at least seven, the classical first-level upper bound
already forces every higher recurrence. -/
theorem pureIgusa_gonality_recurrence_of_prime_level (hp : 7 ≤ p)
    (hbase : 6 * pureGonality K p 1 ≤ p-1) (n : ℕ) :
    pureGonality K p (n+2) = p * pureGonality K p (n+1) := by
  cases n with
  | zero =>
    apply pureIgusa_gonality_recurrence_of_preceding_bound K p 0 (by simpa using show 2 < p by omega)
    simp only [Nat.zero_add, mul_one]
    by_cases h : p = 7
    · subst p
      simp only [Nat.reduceSubDiff, Nat.reducePow, Nat.reduceMul] at hbase ⊢
      omega
    · have hp' : 8 < p := by
        by_contra! H
        have hp8 : p = 8 := by omega
        exact (by decide : ¬ Nat.Prime 8) (hp8 ▸ Fact.out)
      calc
        _ ≤ 48 * (p * pureGonality K p 1) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
        _ = (8*p) * (6 * pureGonality K p 1) := by ring
        _ ≤ (8*p) * (p-1) := Nat.mul_le_mul_left _ hbase
        _ < (p*p) * (p-1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hp' (Fact.out : p.Prime).pos) (by omega)
        _ = _ := by ring
  | succ n =>
    apply pureIgusa_gonality_recurrence_of_large K p (n+1)
    exact (show 24 < 7^2 by decide).trans_le
      ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)))

/-- The binary recurrence follows at every nonexceptional step from the
rationality of the pure curve at level eight. -/
theorem pureIgusa_gonality_recurrence_binary [CharP K 2]
    (hbase : pureGonality K 2 3 = 1) (n : ℕ) (hn : 2 ≤ n) :
    pureGonality K 2 (n+2) = 2 * pureGonality K 2 (n+1) := by
  have h₄ := pureIgusa_gonality_recurrence_of_preceding_bound K 2 2 (by decide)
    (by rw [hbase]; decide)
  have h₄' : pureGonality K 2 4 = 2 := by rw [h₄, hbase]
  by_cases hn' : 4 ≤ n
  · exact pureIgusa_gonality_recurrence_of_large K 2 n ((show 24 < 2^5 by decide).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  have he : n = 2 ∨ n = 3 := by omega
  rcases he with rfl | rfl
  · exact h₄
  · exact pureIgusa_gonality_recurrence_of_preceding_bound K 2 3 (by decide)
      (by rw [h₄']; decide)

/-- The ternary recurrence follows at every nonexceptional step from the
rationality of the pure curve at level nine. -/
theorem pureIgusa_gonality_recurrence_ternary [CharP K 3]
    (hbase : pureGonality K 3 2 = 1) (n : ℕ) (hn : 1 ≤ n) :
    pureGonality K 3 (n+2) = 3 * pureGonality K 3 (n+1) := by
  by_cases hn' : 2 ≤ n
  · exact pureIgusa_gonality_recurrence_of_large K 3 n ((show 24 < 3^3 by decide).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)))
  obtain rfl : n = 1 := by omega
  exact pureIgusa_gonality_recurrence_of_preceding_bound K 3 1 (by decide)
    (by rw [hbase]; decide)

#print axioms twice_pureSigns_index
#print axioms Mark.pureField_finrank
#print axioms Mark.mem_pureField_iff
#print axioms Mark.pureForget_finrank
#print axioms pureIgusa_gonality_dichotomy
#print axioms pureIgusa_gonality_recurrence_of_large
#print axioms pureIgusa_gonality_recurrence
#print axioms pureIgusa_gonality_recurrence_of_preceding_bound
#print axioms pureIgusa_gonality_recurrence_of_prime_level
#print axioms pureIgusa_gonality_recurrence_binary
#print axioms pureIgusa_gonality_recurrence_ternary

end
end IgusaSchweizer
