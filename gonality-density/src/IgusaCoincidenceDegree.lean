import IgusaIntermediateRamification

/-! # Counting coincidences of two functions, including at a common pole -/
open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField
namespace IgusaDegreeDescent
noncomputable section
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Local coefficient of the pullback of the diagonal of ℙ¹ × ℙ¹. -/
def coincidenceOrder (P : Place k L) (x y : L) : ℤ :=
  max (-P.ord x) 0 + max (-P.ord y) 0 + P.ord (y-x)

theorem coincidenceOrder_of_fixed (P : Place k L) (σ : L ≃ₐ[k] L) {x : L}
    (hx : x ≠ 0) (hm : σ x ≠ x) (hP : σ • P = P) (hd : P.degree = 1) :
    1 ≤ coincidenceOrder P x (σ x) := by
  have hy : σ x ≠ 0 := (map_ne_zero σ).mpr hx
  have hord : P.ord (σ x) = P.ord x := by
    have H := Place.ord_decompositionSubgroup_apply (P := P) (F := k)
      (g := ⟨σ, (P.stabilizer_eq_decompositionSubgroup (F := k) ▸ hP : σ ∈ P.integers.decompositionSubgroup k)⟩) x
    exact H
  have hdiff := sub_ne_zero.mpr hm
  have hloc {z : L} (hz : z ∈ P.integers) (hne : σ z ≠ z) : 0 < P.ord (σ z-z) :=
    (P.valuation_lt_one_iff_ord_pos (sub_ne_zero.mpr hne)).mp
      (Place.valuation_apply_sub_lt_one_of_smul_eq_of_degree_eq_one σ P hP hd hz)
  unfold coincidenceOrder
  rw [hord]
  by_cases h : 0 ≤ P.ord x
  · have := hloc (P.mem_integers_iff_ord_nonneg.mpr h) hm
    omega
  · have hi : x⁻¹ ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv]; omega)
    have hne : σ x⁻¹ ≠ x⁻¹ := by simpa using hm
    have hpos := hloc hi hne
    have he : (σ x)⁻¹ - x⁻¹ = -(σ x-x) / (σ x * x) := by field_simp; ring
    rw [map_inv₀,he,P.ord_div (neg_ne_zero.mpr hdiff) (mul_ne_zero hy hx),P.ord_neg,
      P.ord_mul hy hx,hord] at hpos
    omega

/-- If both functions come from an intermediate field, the coincidence order
upstairs is multiplied by the ramification index. -/
theorem coincidenceOrder_pullback {E : Type*} [Field E] [Algebra k E] [Algebra E L]
    [IsScalarTower k E L] [Algebra.IsIntegral E L] (P : Place k L) (x y : E) :
    coincidenceOrder P (algebraMap E L x) (algebraMap E L y) =
      (P.ramificationIdx E : ℤ) * coincidenceOrder (P.restrict k E) x y := by
  unfold coincidenceOrder
  rw [← map_sub, Place.ord_algebraMap_restrict k E P x, Place.ord_algebraMap_restrict k E P y,
    Place.ord_algebraMap_restrict k E P (y-x)]
  have he : 0 ≤ (P.ramificationIdx E : ℤ) := by positivity
  simp only [← mul_neg, mul_add, mul_max_of_nonneg _ _ he, mul_zero]

/-- A further simple coincidence outside a set of double coincidences gives
a strict degree bound. Both functions may have poles at the indicated places. -/
theorem strict_degree_of_double_and_simple [IsAlgClosed k] (hL : IsFunctionField k L)
    (σ : L ≃ₐ[k] L) {x : L} (ht : Transcendental k x) (hm : σ x ≠ x)
    (S : Finset (Place k L)) (Q : Place k L) (hQ : Q ∉ S)
    (hs : ∀ P ∈ S, 2 ≤ coincidenceOrder P x (σ x))
    (hq : 1 ≤ coincidenceOrder Q x (σ x)) :
    S.card < Module.finrank k⟮x⟯ L := by
  classical
  have hyt : Transcendental k (σ x) := (not_congr (isAlgebraic_algHom_iff σ.toAlgHom σ.injective)).mpr ht
  let u := Units.mk0 x ht.ne_zero
  let v := Units.mk0 (σ x) hyt.ne_zero
  let w := Units.mk0 (σ x-x) (sub_ne_zero.mpr hm)
  let D := Divisor.poles hL u + Divisor.poles hL v + Divisor.principal hL w
  have hc (P : Place k L) : D.coeff P = coincidenceOrder P x (σ x) := by
    simp [D, u, v, w, coincidenceOrder, WeilDivisor.coeff_add,Divisor.coeff_poles,Divisor.coeff_principal]
  have h0 (P : Place k L) : 0 ≤ D.coeff P := by
    rw [hc,coincidenceOrder]
    have hb : min (P.ord (σ x)) (P.ord x) ≤ P.ord (σ x-x) := by
      simpa only [P.ord_neg, ← sub_eq_add_neg] using
        P.min_ord_le_ord_add (f := σ x) (g := -x) (by simpa only [← sub_eq_add_neg] using sub_ne_zero.mpr hm)
    omega
  let A : Divisor k L := (2 : ℤ) • (∑ P ∈ S, WeilDivisor.ofPoint P) + WeilDivisor.ofPoint Q
  have hle : A ≤ D := by
    rw [WeilDivisor.le_iff]
    intro P
    simp only [A, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sum_ofPoint]
    by_cases h : P = Q
    · subst P
      simpa [hQ, hc, WeilDivisor.coeff_ofPoint_self] using hq
    · by_cases hm' : P ∈ S
      · simpa [WeilDivisor.coeff_ofPoint_of_ne h,hm',hc] using hs P hm'
      · simpa [WeilDivisor.coeff_ofPoint_of_ne h,hm'] using h0 P
  have hcard : ∑ P ∈ S, Divisor.degree (WeilDivisor.ofPoint P) = (S.card : ℤ) := by
    calc
      _ = ∑ _P ∈ S, (1 : ℤ) := Finset.sum_congr rfl fun P _ => by simp [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hL]
      _ = _ := by simp
  have H := Divisor.degree_le_of_le hle
  change Divisor.degree ((2 : ℤ) • (∑ P ∈ S, WeilDivisor.ofPoint P) + WeilDivisor.ofPoint Q) ≤
    Divisor.degree (Divisor.poles hL u + Divisor.poles hL v + Divisor.principal hL w) at H
  rw [map_add, Divisor.degree_zsmul, map_sum, hcard, Divisor.degree_ofPoint,
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hL, map_add, map_add, Divisor.degree_principal, add_zero,
    Divisor.degree_poles hL u ht, Divisor.degree_poles hL v hyt] at H
  change 2 * (S.card : ℤ) + 1 ≤ (Module.finrank k⟮x⟯ L : ℤ) + Module.finrank k⟮σ x⟯ L at H
  rw [σ.finrank_adjoin_apply] at H
  omega

#print axioms strict_degree_of_double_and_simple
end
end IgusaDegreeDescent
