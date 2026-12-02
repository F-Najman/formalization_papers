import DensityMordellLangDeformationInitialCoeff
import DensityMordellLangFilteredFibreBounds

/-! # Arithmetic costs of the deformed input equations -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Nat

variable {k σ : Type*} [Field k] {r : ℕ}

private theorem expandedDiagonalCuts_as_sub (f : σ → MvPolynomial (σ ⊕ Fin r) k) (e : σ → ℕ)
    (i : σ) :
    let p := rename (Sum.map id Fin.succ) (f i)
    let t : MvPolynomial (σ ⊕ Fin (r+1)) k := X (.inr 0)
    expandedDiagonalCuts f e i = p - t * p + t * X (Sum.inl i : σ ⊕ Fin (r+1)) ^ e i := by
  simp [expandedDiagonalCuts, sub_mul]

theorem card_support_expandedDiagonalCuts_le (f : σ → MvPolynomial (σ ⊕ Fin r) k) (e : σ → ℕ)
    (i : σ) :
    #(expandedDiagonalCuts f e i).support ≤ 2 * #(f i).support + 1 := by
  classical
  let j : σ ⊕ Fin r → σ ⊕ Fin (r+1) := Sum.map id Fin.succ
  have hj : Function.Injective j :=
    Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩
  let p := rename j (f i)
  let t : σ ⊕ Fin (r+1) := Sum.inr 0
  have hp : #p.support = #(f i).support := by
    change #(rename j (f i)).support = _
    rw [support_rename_of_injective hj, card_image_of_injective _ (Finsupp.mapDomain_injective hj)]
  have hs₁ := (card_le_card (MvPolynomial.support_sub _ p (X t * p))).trans (card_union_le _ _)
  have hs₂ := (card_le_card (MvPolynomial.support_add (p := p - X t * p)
    (q := X t * X (Sum.inl i : σ ⊕ Fin (r+1)) ^ e i))).trans (card_union_le _ _)
  have hq : #(X t * p).support = #p.support := by simp
  have hz : #(X t * X (Sum.inl i : σ ⊕ Fin (r+1)) ^ e i : MvPolynomial (σ ⊕ Fin (r+1)) k).support = 1 := by
    rw [support_X_mul, card_map, X_pow_eq_monomial, support_monomial]
    split <;> simp_all
  rw [expandedDiagonalCuts_as_sub]
  change #(p - X t * p + X t * X (Sum.inl i : σ ⊕ Fin (r+1)) ^ e i).support ≤ _
  omega

/-- Giving the deformation variable weight zero leaves the original
parameter-weighted degree budget unchanged. -/
theorem weightedTotalDegree_expandedDiagonalCuts_le
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (e : σ → ℕ) (i : σ)
    (w : Fin r → ℕ) :
    (expandedDiagonalCuts f e i).weightedTotalDegree
      (Sum.elim (0 : σ → ℕ) (Fin.cases 0 w)) ≤
      (f i).weightedTotalDegree (Sum.elim (0 : σ → ℕ) w) := by
  classical
  let j : σ ⊕ Fin r → σ ⊕ Fin (r+1) := Sum.map id Fin.succ
  have hj : Function.Injective j :=
    Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩
  let p := rename j (f i)
  let t : σ ⊕ Fin (r+1) := Sum.inr 0
  let u := Sum.elim (0 : σ → ℕ) (Fin.cases 0 w)
  have hp : p.weightedTotalDegree u = (f i).weightedTotalDegree (Sum.elim (0 : σ → ℕ) w) := by
    change (rename j (f i)).weightedTotalDegree _ = _
    rw [weightedTotalDegree_rename_of_injective hj]
    congr 1
    funext a
    cases a <;> rfl
  rw [expandedDiagonalCuts_as_sub, ← hp]
  change (p - X t * p + X t * X (Sum.inl i : σ ⊕ Fin (r+1)) ^ e i).weightedTotalDegree u ≤ p.weightedTotalDegree u
  apply Finset.sup_le
  intro m hm
  obtain h | h := mem_union.mp (MvPolynomial.support_add hm)
  · obtain h | h := mem_union.mp (MvPolynomial.support_sub _ _ _ h)
    · exact le_weightedTotalDegree _ h
    · rw [support_X_mul] at h
      obtain ⟨a, ha, rfl⟩ := mem_map.mp h
      change Finsupp.weight u (Finsupp.single t 1 + a) ≤ _
      simpa [map_add, Finsupp.weight_single, t, u] using le_weightedTotalDegree u ha
  · rw [support_X_mul, X_pow_eq_monomial] at h
    obtain ⟨a, ha, rfl⟩ := mem_map.mp h
    have ha' : a = Finsupp.single (.inl i) (e i) := by
      simpa [support_monomial, one_ne_zero] using ha
    change Finsupp.weight u (Finsupp.single t 1 + a) ≤ _
    rw [ha', map_add, Finsupp.weight_single, Finsupp.weight_single]
    simp [t, u]

/-- A cut with a coefficient equal to one has an expanded family with the
same projective coefficient height up to the archimedean triangle bound. -/
theorem logHeight_expandedDiagonalCuts_le [NumberField k]
    (f : σ → MvPolynomial (σ ⊕ Fin r) k) (e : σ → ℕ) (i : σ)
    (h₁ : ∃ a : (σ ⊕ Fin r) →₀ ℕ, (f i).coeff a = 1) :
    (expandedDiagonalCuts f e i).logHeight ≤ (f i).logHeight + totalWeight k * Real.log 3 := by
  classical
  let j : σ ⊕ Fin r → σ ⊕ Fin (r+1) := Sum.map id Fin.succ
  have hj : Function.Injective j :=
    Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩
  let p := rename j (f i)
  let t : σ ⊕ Fin (r+1) := Sum.inr 0
  let q : MvPolynomial (σ ⊕ Fin (r+1)) k := X t * p
  let z : MvPolynomial (σ ⊕ Fin (r+1)) k := X t * X (Sum.inl i : σ ⊕ Fin (r+1)) ^ e i
  let F := expandedDiagonalCuts f e i
  have hF : F = p - q + z := expandedDiagonalCuts_as_sub f e i
  have hcoeff (a : (σ ⊕ Fin (r+1)) →₀ ℕ) :
      F.coeff a = p.coeff a - q.coeff a + z.coeff a := by
    have hh := congrArg (fun Q : MvPolynomial (σ ⊕ Fin (r+1)) k ↦ Q.coeff a) hF
    simpa only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] using hh
  let M (v : AbsoluteValue k ℝ) := ⨆ a : p.support, v (p.coeff a.val)
  have hM (v : AbsoluteValue k ℝ) : 1 ≤ M v := by
    obtain ⟨a, ha⟩ := h₁
    have hb : p.coeff (a.mapDomain j) = 1 := (coeff_rename_mapDomain j hj _ _).trans ha
    have hab := MvPolynomial.mem_support_iff.mpr (hb.trans_ne one_ne_zero)
    exact Finite.le_ciSup_of_le ⟨a.mapDomain j, hab⟩ (by simp [hb])
  have hp (v : AbsoluteValue k ℝ) (a : (σ ⊕ Fin (r+1)) →₀ ℕ) : v (p.coeff a) ≤ M v := by
    by_cases ha : a ∈ p.support
    · exact Finite.le_ciSup_of_le ⟨a, ha⟩ le_rfl
    · simpa [MvPolynomial.notMem_support_iff.mp ha] using zero_le_one.trans (hM v)
  have hq (v : AbsoluteValue k ℝ) (a : (σ ⊕ Fin (r+1)) →₀ ℕ) : v (q.coeff a) ≤ M v := by
    change v ((X t * p).coeff a) ≤ _
    rw [coeff_X_mul']
    split
    · exact hp v _
    · simpa using zero_le_one.trans (hM v)
  have hz (v : AbsoluteValue k ℝ) (a : (σ ⊕ Fin (r+1)) →₀ ℕ) : v (z.coeff a) ≤ M v := by
    simp only [z, X_pow_eq_monomial, coeff_X_mul']
    split
    · rw [coeff_monomial]
      split
      · simpa using hM v
      · simpa using zero_le_one.trans (hM v)
    · simpa using zero_le_one.trans (hM v)
  have hm : F.mulHeight ≤ (3 : ℝ) ^ totalWeight k * p.mulHeight := by
    rw [MvPolynomial.mulHeight_eq_support F, MvPolynomial.mulHeight_eq_support p]
    have h := Height.mulHeight_le_of_forall_iSup_le
      (fun a : p.support ↦ p.coeff a.val) (fun a : F.support ↦ F.coeff a.val)
      (by norm_num : (1 : ℝ) ≤ 3) (p := 1)
    rw [pow_one] at h
    apply h
    · intro v _
      rw [pow_one]
      refine Real.iSup_le (fun a ↦ ?_) (by have := hM v; positivity)
      rw [hcoeff a.val]
      have hsum := v.add_le (p.coeff a.val - q.coeff a.val) (z.coeff a.val)
      have hsub := v.add_le (p.coeff a.val) (-q.coeff a.val)
      rw [← sub_eq_add_neg, v.map_neg] at hsub
      linarith [hp v a.val, hq v a.val, hz v a.val]
    · intro v hv
      rw [pow_one]
      refine Real.iSup_le (fun a ↦ ?_) (le_trans zero_le_one (hM v))
      rw [hcoeff a.val]
      refine (isNonarchimedean v hv _ _).trans (max_le ?_ (hz v _))
      rw [sub_eq_add_neg]
      refine (isNonarchimedean v hv _ _).trans (max_le (hp v _) ?_)
      simpa only [v.map_neg] using hq v a.val
  have hlog := Real.log_le_log (MvPolynomial.mulHeight_pos F) hm
  rw [Real.log_mul (by positivity) (MvPolynomial.mulHeight_pos p).ne', Real.log_pow,
    ← MvPolynomial.logHeight_eq_log_mulHeight, ← MvPolynomial.logHeight_eq_log_mulHeight] at hlog
  rw [show p.logHeight = (f i).logHeight from
    MvPolynomial.logHeight_rename _ hj] at hlog
  linarith

end GonalityDensity

#print axioms GonalityDensity.card_support_expandedDiagonalCuts_le
#print axioms GonalityDensity.weightedTotalDegree_expandedDiagonalCuts_le
#print axioms GonalityDensity.logHeight_expandedDiagonalCuts_le
