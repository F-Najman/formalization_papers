import IgusaFirstPureGonality
import IgusaUnitForgetEquivariance

/-! # The strict bound for pure quotients with a non-sign unit modulo p -/
open TauCeti AlgebraicGeometry IgusaGonality IgusaMarkedTower IgusaAllTame IgusaAuxiliaryCurve
open IgusaModularDegree IgusaSchweizer
open scoped IntermediateField MatrixGroups
set_option backward.isDefEq.respectTransparency false
namespace IgusaPoonen
noncomputable section

/-- Reduction of the Igusa units, keeping the trivial tame level. -/
def pureUnitReduction (p : ℕ) {a b : ℕ} (h : a ≤ b) :
    LevelGroup p b 1 →* LevelGroup p a 1 :=
  (ZMod.unitsMap (pow_dvd_pow p h)).prodMap (MonoidHom.id _)

@[simp] theorem pureUnitReduction_refl (p a : ℕ) : pureUnitReduction p (le_refl a) = MonoidHom.id _ := by
  ext u : 1
  exact Prod.ext (congrArg (fun (s : (ZMod (p^a))ˣ →* _) => s u.1) (ZMod.unitsMap_self _)) rfl

theorem pureUnitReduction_comp (p : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (pureUnitReduction p hab).comp (pureUnitReduction p hbc) = pureUnitReduction p (hab.trans hbc) := by
  ext u : 1
  exact Prod.ext (congrArg (fun (s : (ZMod (p^c))ˣ →* _) => s u.1) (ZMod.unitsMap_comp _ _)) rfl

@[simp] theorem pureUnitReduction_sign (p : ℕ) {a b : ℕ} (h : a ≤ b) :
    pureUnitReduction p h (diagonalSign p b 1) = diagonalSign p a 1 := by
  refine Prod.ext ?_ rfl
  apply Units.ext
  change (ZMod.castHom (pow_dvd_pow p h) _) (-1) = -1
  exact (map_neg (ZMod.castHom (pow_dvd_pow p h) _) (1 : ZMod (p^b))).trans (congrArg Neg.neg (map_one _))
end
end IgusaPoonen

namespace IgusaMarkedTower.Mark
noncomputable section
open IgusaPoonen
variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M)

private theorem fine_degree_descends (n : ℕ) (hp : 2 < p)
    (z : (T.positive (n+1)).functionField)
    (hd : 12 * Module.finrank K⟮z⟯ (T.positive (n+1)).functionField ≤
      (p^(n+2)).totient * principalIndex M) :
    ∃ w : (T.positive n).functionField, (T.forget n).functionFieldMap.hom w = z ∧
      12 * Module.finrank K⟮w⟯ (T.positive n).functionField ≤ (p^(n+1)).totient * principalIndex M := by
  let f := (T.forget n).functionFieldAlgHom K
  have hp' := (Fact.out : p.Prime)
  have hc : 0 < principalIndex M := by simpa [signs_index T.fine] using (signs p 0 M).index_pos
  have hn : 2 < p^(n+1) := hp.trans_le (Nat.le_self_pow (by omega) _)
  have hφ : (p^(n+2)).totient = p * (p^(n+1)).totient := by
    change (p^((n+1)+1)).totient = p*(p^(n+1)).totient
    rw [Nat.totient_prime_pow_succ hp', Nat.totient_prime_pow_succ hp', pow_succ]
    ring
  have hz : z ∈ previousPullbacks T (n+1) := by
    by_contra h
    have H := lemma_7_3 T (n+1) z h
    have hm := Nat.mul_le_mul_left 2 hd
    rw [show n+2 = (n+1)+1 by rfl, Nat.totient_prime_pow_succ hp'] at hm
    have ht := Nat.mul_lt_mul_of_pos_right hn
      (Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hp'.one_lt) hc) (pow_pos hp'.pos (n+1)))
    rw [two_mul (n+1), pow_add] at H
    nlinarith only [H, hm, ht]
  obtain ⟨w,rfl⟩ := hz
  have h := degree_pullback f w
  have hf : Module.finrank f.fieldRange (T.positive (n+1)).functionField = p := (T.stepQuotient n).1
  rw [hf] at h
  have hd' := (Nat.mul_le_mul_left 12 h.ge).trans hd
  rw [hφ] at hd'
  refine ⟨w,rfl,Nat.le_of_mul_le_mul_right ?_ hp'.pos⟩
  convert hd' using 1 <;> ring

private theorem fixed_descends (n : ℕ) (H : Subgroup (LevelGroup p (n+2) 1))
    (w : (T.positive n).functionField)
    (hw : (T.forget n).functionFieldMap.hom w ∈ T.pureSubgroupField (n+1) H) :
    w ∈ T.pureSubgroupField n (H.map (pureUnitReduction p (Nat.le_succ (n+1)))) := by
  let _ : Subsingleton SL(2,ZMod 1) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨a,ha,he⟩ := hg
  have he₁ := congrArg Prod.fst he
  change ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n+1))) a.1 = g.1 at he₁
  have hmem : (a.1,g.2) ∈ H.comap (tameReduction p (n+2) (one_dvd M)) := by
    exact (show tameReduction p (n+2) (one_dvd M) (a.1,g.2) = a from Prod.ext rfl (Subsingleton.elim _ _)) ▸ ha
  have hfix := (IntermediateField.mem_fixedField_iff _ _).mp hw _ ⟨(a.1,g.2),hmem,rfl⟩
  apply (T.forget n).functionFieldMap.hom.injective
  have h := T.jointFieldAction_forget n a.1 g.2 w
  rw [he₁] at h
  exact h.symm.trans hfix

private theorem residue_bound_of_descent (hp : 2 < p)
    (n : ℕ) (H : Subgroup (LevelGroup p (n+1) 1)) (hH : diagonalSign p (n+1) 1 ∈ H)
    (z : T.pureSubgroupField n H) (ht : Transcendental K z.val)
    (hdeg : 12 * Module.finrank K⟮z.val⟯ (T.positive n).functionField ≤
      (p^(n+1)).totient * principalIndex M) :
    Nat.card (H.map (pureUnitReduction p (by omega : 1 ≤ n+1))) ≤ 2 := by
  induction n with
  | zero =>
    rw [show pureUnitReduction p (by decide : 1 ≤ 0+1) = MonoidHom.id _ from pureUnitReduction_refl p 1, Subgroup.map_id]
    by_contra! hsize
    let A := T.pureSubgroupField 0 H
    have hx : Transcendental K z := (not_congr (isAlgebraic_algHom_iff A.val A.val.injective)).mp ht
    have hg := gonality_le_finrank_adjoin hx
    have h := degree_pullback A.val z
    rw [IntermediateField.fieldRange_val] at h
    change Module.finrank K⟮z.val⟯ _ = Module.finrank K⟮z⟯ A * Module.finrank A _ at h
    have hd := (Nat.mul_le_mul_left 12 h.ge).trans (hdeg.trans_eq (T.pureSubgroup_degree_index 0 H hH).symm)

    have hpos : 0 < Module.finrank A (T.positive 0).functionField := by
      have hh := T.pureSubgroup_degree_index 0 H hH
      have hc : 0 < principalIndex M := by simpa [signs_index T.fine] using (signs p 0 M).index_pos
      exact Nat.pos_of_mul_pos_right (hh.symm ▸ Nat.mul_pos (Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)) hc)
    have hlow : 12 * gonality K A ≤ H.index := by
      apply (Nat.mul_le_mul_left 12 hg).trans
      apply Nat.le_of_mul_le_mul_right _ hpos
      convert hd using 1 <;> ring
    have h2 := Nat.mul_lt_mul_of_pos_right hsize H.index_pos
    have hi := H.index_pos
    have hc : Nat.card H * H.index = p-1 := H.card_mul_index.trans
      ((pure_card_levelGroup p 1).trans (by simp [Nat.totient_prime (Fact.out : p.Prime)]))
    have hlt : 2 * H.index < p-1 := h2.trans_eq hc
    rcases T.first_quotient_alternative H hH with h | h
    · change H.index ≤ gonality K A at h
      omega
    · change p-1 ≤ 24 * gonality K A at h
      exact (not_lt_of_ge (Nat.mul_le_mul_left 2 hlow)) (by rw [← mul_assoc]; exact hlt.trans_le h)
  | succ n ih =>
    let r := pureUnitReduction p (Nat.le_succ (n+1))
    obtain ⟨w, hw, hd⟩ := T.fine_degree_descends n hp z.val hdeg
    have hw' : w ∈ T.pureSubgroupField n (H.map r) := T.fixed_descends n H w (hw ▸ z.property)
    have hH' : diagonalSign p (n+1) 1 ∈ H.map r :=
      ⟨_,hH,pureUnitReduction_sign p _⟩
    let f := (T.forget n).functionFieldAlgHom K
    have ht' : Transcendental K w := (not_congr (isAlgebraic_algHom_iff f f.injective)).mp
      (show Transcendental K (f w) from hw ▸ ht)
    have h := ih (H.map r) hH' ⟨w,hw'⟩ ht' hd
    rwa [Subgroup.map_map,pureUnitReduction_comp] at h

private theorem residue_bound_to_gonality (hp : 2 < p)
    (n : ℕ) (H : Subgroup (LevelGroup p (n+1) 1)) (hH : diagonalSign p (n+1) 1 ∈ H)
    (hsize : 2 < Nat.card (H.map (pureUnitReduction p (by omega : 1 ≤ n+1)))) :
    H.index < 12*gonality K (T.pureSubgroupField n H) := by
  let A := T.pureSubgroupField n H
  have hA : IsFunctionField K A := (quotientField T (one_dvd M) (n+1) H).isFunctionField
  obtain ⟨z,ht,hg⟩ := exists_finrank_adjoin_eq_gonality hA
  have htr := (not_congr (isAlgebraic_algHom_iff A.val A.val.injective)).mpr ht
  by_contra! h
  apply hsize.not_ge
  apply T.residue_bound_of_descent hp n H hH z htr
  have hd := degree_pullback A.val z
  rw [IntermediateField.fieldRange_val,hg] at hd
  refine (Nat.mul_le_mul_left 12 hd.le).trans ?_
  rw [← T.pureSubgroup_degree_index n H hH]
  calc
    _ = (12 * gonality K A) * Module.finrank A (T.positive n).functionField := by ring
    _ ≤ H.index * Module.finrank A (T.positive n).functionField := Nat.mul_le_mul_right _ h
    _ = _ := mul_comm _ _
end
end IgusaMarkedTower.Mark

namespace IgusaPoonen
noncomputable section
variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]

/-- Every subgroup with more than the two signs after reduction modulo p
satisfies the strict inequality at all exponents. -/
theorem pureIgusa_gonality_bound_of_residue_subgroup (n : ℕ)
    (H : Subgroup (LevelGroup p (n+1) 1)) (hH : diagonalSign p (n+1) 1 ∈ H)
    (hsize : 2 < Nat.card (H.map (pureUnitReduction p (by omega : 1 ≤ n+1)))) :
    H.index < 12 * pureQuotientGonality K p (n+1) H := by
  by_cases hp : p = 2
  · subst p
    exact pureIgusa_gonality_bound_binary K _ H hH
  let _ : NeZero (presentationLevel p 1) := ⟨by have := four_le_presentationLevel_of_small (p := p) (by decide : 1 ≤ 2); omega⟩
  let T := purePresentation K p
  have he := (quotientCurveFunctionField T (one_dvd _) (n+1) H).gonality_eq
  change pureQuotientGonality K p (n+1) H = _ at he
  rw [he]
  exact T.residue_bound_to_gonality (by have := (Fact.out : p.Prime).two_le; omega) n H hH hsize

/-- Equality in the weak bound requires characteristic 1 modulo 24, index
divisible by 12, and precisely the two signs in the subgroup modulo p. -/
theorem pureIgusa_equality_constraints (n : ℕ) (H : Subgroup (LevelGroup p (n+1) 1))
    (hH : diagonalSign p (n+1) 1 ∈ H)
    (h : H.index = 12 * pureQuotientGonality K p (n+1) H) :
    p % 24 = 1 ∧ 12 ∣ H.index ∧ H.map (pureUnitReduction p (by omega : 1 ≤ n+1)) = signs p 1 1 := by
  have hp : 2 < p := by
    by_contra! hsmall
    exact (pureIgusa_gonality_bound_of_prime_le_23 K (hsmall.trans (by decide)) _ H hH).ne h
  have hm : p % 24 = 1 := by
    by_contra hn
    exact (pureIgusa_gonality_bound_of_mod_ne_one K hp hn _ H hH).ne h
  refine ⟨hm,⟨_,h⟩,?_⟩
  let r := pureUnitReduction p (by omega : 1 ≤ n+1)
  have hc : Nat.card (H.map r) ≤ 2 := by
    by_contra! hsize
    exact (pureIgusa_gonality_bound_of_residue_subgroup K n H hH hsize).ne h
  have hs : signs p 1 1 ≤ H.map r := Subgroup.zpowers_le.mpr ⟨_, hH, pureUnitReduction_sign p _⟩
  have hcard := (signs p 1 1).card_mul_index
  rw [pure_card_levelGroup] at hcard
  have htwo := IgusaSchweizer.twice_pureSigns_index (p := p) (e := 1) (by simpa using hp)
  have heq : Nat.card (signs p 1 1) = 2 := Nat.eq_of_mul_eq_mul_right (signs p 1 1).index_pos
    (hcard.trans htwo.symm)
  exact (Subgroup.eq_of_le_of_card_ge hs (hc.trans_eq heq.symm)).symm

#print axioms pureIgusa_gonality_bound_of_residue_subgroup
#print axioms pureIgusa_equality_constraints
end
end IgusaPoonen
