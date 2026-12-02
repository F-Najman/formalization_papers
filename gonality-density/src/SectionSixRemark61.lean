import Remark61Density
import Remark61ClosedInput
import Remark61Tower

/-!
# Remark 6.1

The density threshold scales by the square of a prime already dividing
the level. The marked isogeny tower therefore gives sporadic closed points
at every level in the tower.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open SporadicIsogenyDescent CongruenceSubgroup TheoremTwelve
open Remark61Tower
open scoped WeierstrassCurve Classical

namespace Remark61

noncomputable section

/-- The levels in the tower are at least the initial level. -/
theorem level_ge_five {p N : ℕ} (hN : 5 ≤ N) (hp : p.Prime) (k : ℕ) :
    5 ≤ p ^ k * N := by
  have hpos : 0 < p ^ k := Nat.pow_pos hp.pos
  exact hN.trans (Nat.le_mul_of_pos_left N hpos)

/-- The auxiliary prime stays prime to the level throughout the tower. -/
theorem auxiliary_prime_not_dvd {p N ℓ : ℕ} (hℓ : ℓ.Prime)
    (hpN : p ∣ N) (good : ¬ ℓ ∣ N) (k : ℕ) : ¬ ℓ ∣ p ^ k * N := by
  intro hd
  rcases hℓ.dvd_mul.mp hd with hd | hd
  · exact good ((hℓ.dvd_of_dvd_pow hd).trans hpN)
  · exact good hd

/-- A geometric j-value represented by an elliptic curve in a given geometric
isogeny class. -/
def InGeometricIsogenyClass {Ω : Type} [Field Ω] (W : WeierstrassCurve Ω) (j : Ω) : Prop :=
  ∃ (V : WeierstrassCurve Ω) (_ : V.IsElliptic), V.j = j ∧
    Nonempty (Isogeny W.toAffine V.toAffine)

/-- An infinite sequence of distinct geometric j-values, realized by
sporadic points at levels `p^k N` in the required isogeny class. -/
def SporadicJTower {Ω : Type} [Field Ω] (W : WeierstrassCurve Ω) [W.IsElliptic]
    {p N : ℕ} (hN : 5 ≤ N) (hp : p.Prime) (oddDegree : Prop) (degree : ℕ) : Prop :=
  ∃ a : ℕ → Ω, Function.Injective a ∧ a 0 = W.j ∧
    (∀ k, InGeometricIsogenyClass W (a k)) ∧
    ∀ k, SporadicJ Ω (p ^ k * N) ((by decide : 4 ≤ 5).trans (level_ge_five hN hp k))
      (a k) oddDegree (degree * p ^ (2 * k))

private theorem level_ge_four_of_five {N : ℕ} (hN : 5 ≤ N) : 4 ≤ N :=
  (Nat.le_succ 4).trans hN

private theorem SporadicJ.mono {Ω : Type} [Field Ω] {N : ℕ} {hN : 4 ≤ N} {j : Ω}
    {a b : Prop} {d e : ℕ} (h : SporadicJ Ω N hN j a d) (hde : d ≤ e) (hab : b → a) :
    SporadicJ Ω N hN j b e := by
  obtain ⟨y, t, ht, hj, hs, hd, ho⟩ := h
  exact ⟨y, t, ht, hj, hs, hd.trans hde, ho ∘ hab⟩

set_option backward.isDefEq.respectTransparency false in
/-- The prime-isogeny tower from a marked number-field model consists of
sporadic points when the initial field degree is below the density threshold. -/
theorem sporadic_j_tower_of_marked_curve {Ω : Type} [Field Ω] [CharZero Ω] [IsSepClosed Ω]
    (A : MarkedCurve Ω) {p N ℓ : ℕ} (hN : 5 ≤ N) (hp : p.Prime) (hpN : p ∣ N)
    (hℓ : ℓ.Prime) (good : ¬ ℓ ∣ N) (small : (Module.finrank ℚ A.K : ℚ) < threshold ℓ N)
    (hP : addOrderOf A.point = N) (hNonCM : ¬A.geometricCurve.HasGeometricCM) :
    SporadicJTower A.geometricCurve hN hp (Odd p ∧ Odd (Module.finrank ℚ A.K))
      (Module.finrank ℚ A.K) := by
  have hN0 : N ≠ 0 := by omega
  let T := buildTower hp hN0 hpN A hP
  let a (k : ℕ) : Ω := (T.stage k).geometricCurve.j
  refine ⟨a, T.j_injective hp hN0 hNonCM, ?_, ?_, ?_⟩
  · exact congrArg (fun B : MarkedCurve Ω ↦ B.geometricCurve.j) T.stage_zero
  · intro k
    exact ⟨(T.stage k).geometricCurve, inferInstance, rfl, ⟨(T.isogenyToBase k).dual⟩⟩
  · intro k
    let B := T.stage k
    have hbound : (Module.finrank ℚ B.K : ℚ) ≤
        (Module.finrank ℚ A.K : ℚ) * (((p : ℚ) ^ 2) ^ k) := by
      rw [← pow_mul]
      exact_mod_cast T.field_bound k
    have hpPos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
    have hfactor : (0 : ℚ) < (((p : ℚ) ^ 2) ^ k) := pow_pos (pow_pos hpPos _) _
    have hsmall : (Module.finrank ℚ B.K : ℚ) < threshold ℓ (p ^ k * N) := calc
      _ ≤ _ := hbound
      _ < threshold ℓ N * (((p : ℚ) ^ 2) ^ k) := mul_lt_mul_of_pos_right small hfactor
      _ = threshold ℓ (p ^ k * N) := by rw [tower_threshold hN hp hpN, mul_comm]
    have hspor := sporadicJ_of_mark (Ω := Ω) (level_ge_five hN hp k) hℓ
      (auxiliary_prime_not_dvd hℓ hpN good k) hsmall B.curve B.point (T.order_eq k)
    exact hspor.mono (T.field_bound k) fun h ↦ T.field_odd h.1 h.2 k

set_option backward.isDefEq.respectTransparency false in
/-- Remark 6.1 for a closed noncuspidal point of the proper modular curve.
The starting marked curve is defined over the actual residue field. -/
theorem sporadic_j_tower_of_closed_point {p N ℓ : ℕ} (hN : 5 ≤ N) (hp : p.Prime) (hpN : p ∣ N)
    (hℓ : ℓ.Prime) (good : ¬ ℓ ∣ N) (x : rationalYOne N)
    (hx : IsClosed ({SectionFive.inclusion N (level_ge_four_of_five hN) x} : Set (SectionFive.curve N (level_ge_four_of_five hN))))
    (small : ((SectionFive.curve N (level_ge_four_of_five hN) ↘ Spec (.of ℚ)).residueDegree
      (SectionFive.inclusion N (level_ge_four_of_five hN) x) : ℚ) < threshold ℓ N)
    (hNonCM : ¬(Remark61ClosedInput.pointCurve x).HasGeometricCM) :
    let Ω := SeparableClosure (Remark61ClosedInput.PointField x)
    SporadicJTower ((Remark61ClosedInput.pointCurve x)⁄Ω) hN hp
      (Odd p ∧ Odd ((SectionFive.curve N (level_ge_four_of_five hN) ↘ Spec (.of ℚ)).residueDegree
        (SectionFive.inclusion N (level_ge_four_of_five hN) x)))
      ((SectionFive.curve N (level_ge_four_of_five hN) ↘ Spec (.of ℚ)).residueDegree
        (SectionFive.inclusion N (level_ge_four_of_five hN) x)) := by
  let K := Remark61ClosedInput.PointField x
  let Ω := SeparableClosure K
  have h4 : 4 ≤ N := by omega
  have : NumberField K :=
    Remark61ClosedInput.numberField h4 (Remark61ClosedInput.isClosed_of_compact_closed h4 hx)
  let A := MarkedCurve.of (Ω := Ω) (Remark61ClosedInput.pointCurve x)
    (Remark61ClosedInput.markedPoint x)
  have hdeg : Module.finrank ℚ A.K =
      (SectionFive.curve N h4 ↘ Spec (.of ℚ)).residueDegree (SectionFive.inclusion N h4 x) :=
    Remark61ClosedInput.finrank_eq_compact_degree h4 x
  have hs : (Module.finrank ℚ A.K : ℚ) < threshold ℓ N := by rwa [hdeg]
  have hCM : ¬A.geometricCurve.HasGeometricCM :=
    GonalityIsogenyClass.not_hasGeometricCM_map_of_isAlgebraic hNonCM
  have h := sporadic_j_tower_of_marked_curve A hN hp hpN hℓ good hs
    (Remark61ClosedInput.markedPoint_order h4 x) hCM
  rw [hdeg] at h
  exact h

/-- At every level other than a power of two one can choose an odd prime for the
tower and hence keep odd residue degrees at every stage from an odd-degree start. -/
theorem exists_odd_tower_of_closed_point {N ℓ : ℕ} (hN : 5 ≤ N) (hn : ∀ k : ℕ, N ≠ 2^k)
    (hℓ : ℓ.Prime) (good : ¬ ℓ ∣ N) (x : rationalYOne N)
    (hx : IsClosed ({SectionFive.inclusion N (level_ge_four_of_five hN) x} : Set (SectionFive.curve N (level_ge_four_of_five hN))))
    (small : ((SectionFive.curve N (level_ge_four_of_five hN) ↘ Spec (.of ℚ)).residueDegree
      (SectionFive.inclusion N (level_ge_four_of_five hN) x) : ℚ) < threshold ℓ N)
    (hNonCM : ¬(Remark61ClosedInput.pointCurve x).HasGeometricCM) :
    let d := (SectionFive.curve N (level_ge_four_of_five hN) ↘ Spec (.of ℚ)).residueDegree
      (SectionFive.inclusion N (level_ge_four_of_five hN) x)
    ∃ (p : ℕ) (hp : p.Prime), p ∣ N ∧ Odd p ∧
      SporadicJTower ((Remark61ClosedInput.pointCurve x)⁄(SeparableClosure
        (Remark61ClosedInput.PointField x))) hN hp (Odd d) d := by
  obtain ⟨k, m, hm, hNm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : N ≠ 0)
  have hm1 : m ≠ 1 := fun h ↦ hn k (by simpa [h] using hNm)
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm1
  have hpN : p ∣ N := hNm ▸ hpm.trans (dvd_mul_left m _)
  have ho : Odd p := hm.of_dvd_nat hpm
  obtain ⟨a, hi, h0, hisog, hs⟩ :=
    sporadic_j_tower_of_closed_point hN hp hpN hℓ good x hx small hNonCM
  exact ⟨p,hp,hpN,ho,a,hi,h0,hisog,fun k ↦ (hs k).mono (le_refl _) (fun hd ↦ ⟨ho,hd⟩)⟩

/-- The first value in the closed-point tower is the geometric value of the
modular j-coordinate of the input point. -/
theorem geometric_j_of_closed_input {N : ℕ} (x : rationalYOne N) :
    let K := Remark61ClosedInput.PointField x
    let Ω := SeparableClosure K
    ((Remark61ClosedInput.pointCurve x)⁄Ω).j = algebraMap K Ω (rationalYOneJAt x) := by
  change ((Remark61ClosedInput.pointCurve x).map
    (algebraMap (Remark61ClosedInput.PointField x) (SeparableClosure (Remark61ClosedInput.PointField x)))).j = _
  rw [WeierstrassCurve.map_j, Remark61ClosedInput.pointCurve_j]

open XOne37Sextic GonalityIsogenyClass

local instance : DecidableEq Sextic := Classical.decEq Sextic

/-- The auxiliary-prime-3 threshold at level 37 equals 57/8. -/
theorem threshold_three_thirtySeven : threshold 3 37 = 57 / 8 := by
  rw [threshold, ← gammaOneJordanIndex_eq_modularIndex 37 (by decide), gammaOneJordanIndex,
    ArithmeticFunction.jordanTotient_eq_prod 2 (by decide : (37 : ℕ) ≠ 0),
    (by decide : Nat.Prime 37).primeFactors, Finset.prod_singleton]
  norm_num

private theorem thirtySeven_level_ge_four (k : ℕ) : 4 ≤ 37 ^ (k + 1) := by
  rw [pow_succ]
  exact (by decide : 4 ≤ 37).trans (Nat.le_mul_of_pos_left 37 (by positivity))

set_option backward.isDefEq.respectTransparency false in
/-- The explicit sextic point gives pairwise distinct sporadic j-values on
`X₁(37^{k+1})` in the geometric isogeny class of 1225.b2. -/
theorem sextic_prime_power_sporadic_j :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ a 0 = -9317 ∧
      (∀ k, IsIn1225b2IsogenyClass (a k)) ∧
      ∀ k, SporadicJ SexticClosure (37 ^ (k + 1))
        (thirtySeven_level_ge_four k) (a k) False (6 * 37 ^ (2 * k)) := by
  let A := MarkedCurve.of (Ω := SexticClosure) curve point
  have hs : (Module.finrank ℚ A.K : ℚ) < threshold 3 37 := by
    change (Module.finrank ℚ Sextic : ℚ) < _
    rw [degree_sextic, threshold_three_thirtySeven]
    norm_num
  have hCM : ¬A.geometricCurve.HasGeometricCM :=
    sexticCurve_nonCM_of_rational_model rationalCurve1225b2_nonCM
  obtain ⟨a, ha, h0, hisog, hsp⟩ := sporadic_j_tower_of_marked_curve A
    (by decide : 5 ≤ 37) (by decide : Nat.Prime 37) dvd_rfl (by decide : Nat.Prime 3)
    (by decide : ¬ 3 ∣ 37) hs point_order hCM
  have hj : A.geometricCurve.j = -9317 := by
    change (curve.map (algebraMap Sextic SexticClosure)).j = _
    rw [WeierstrassCurve.map_j, curve_j]
    simp only [map_neg, map_ofNat]
  refine ⟨a, ha, h0.trans hj, ?_, ?_⟩
  · intro k
    obtain ⟨V, hV, hVj, ⟨φ⟩⟩ := hisog k
    obtain ⟨ψ⟩ := sexticCurve_geometric_isogeny_from_rational_model
    exact ⟨V, hV, hVj, ⟨φ.comp ψ⟩⟩
  · intro k
    have hk := (hsp k).mono (b := False) (e := 6 * 37 ^ (2 * k)) (by
      change Module.finrank ℚ Sextic * 37 ^ (2 * k) ≤ 6 * 37 ^ (2 * k)
      rw [degree_sextic]) False.elim
    simpa only [pow_succ] using hk

end

end Remark61
