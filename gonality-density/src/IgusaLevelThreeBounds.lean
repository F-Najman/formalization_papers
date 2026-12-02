import IgusaLevelThreeGonality
import IgusaHesseComponentMass
import IgusaComponentQuotients
import IgusaUnitQuotient

/-! # The supersingular contribution and descent at every Igusa level over X(3) -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass IgusaMarkedTower IgusaGonality
open scoped IntermediateField
namespace IgusaLevelThreeGonality
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] (T : Mark K p 3)

theorem supersingularCount : T.supersingularCount = p-1 := by
  let e : T.SupersingularPointsOn ≃ IgusaHesseComponent.SupersingularCenters (p := p) T.point :=
    Equiv.subtypeEquivRight fun y => by
      change (_ ∈ componentOpen K 3 T.tame T.fine T.point ∧ _) ↔ _
      rw [← SetLike.mem_coe, componentOpen_coe]
      rfl
  exact (Nat.card_congr e).trans (IgusaHesseComponent.card_supersingularCenters T.tame T.point)

theorem numericalMass : (p-1)*principalIndex 3 ≤ 12*T.supersingularCount := by
  rw [supersingularCount, IgusaLevelThreeBinary.principalIndex_three, mul_comm]

/-- Lemma 7.3 on the first step of either level-three component. -/
theorem first_bound {z : (T.positive 0).functionField}
    (hz : z ∉ Set.range (T.projection 0).functionFieldMap.hom) :
    p-1 ≤ 2*Module.finrank K⟮z⟯ (T.positive 0).functionField := by
  simpa only [← supersingularCount T] using T.first_degree z hz

/-- Lemma 7.3 on every wild step of either level-three component. -/
theorem wild_bound (n : ℕ) {z : (T.positive (n+1)).functionField}
    (hz : z ∉ Set.range (T.forget n).functionFieldMap.hom) :
    (p-1)*p^(2*(n+1)) ≤ 2*Module.finrank K⟮z⟯ (T.positive (n+1)).functionField := by
  simpa only [supersingularCount] using T.wild_degree n z hz

/-- Corollary 7.4 at tame level three, for the actual morphism to the tame component. -/
theorem corollary_7_4 (n : ℕ) {z : (T.positive n).functionField}
    (hsmall : 24*Module.finrank K⟮z⟯ (T.positive n).functionField < (p^(n+1)).totient*principalIndex 3) :
    z ∈ Set.range (T.projection n).functionFieldMap.hom :=
  T.descent_of_count (numericalMass T) n hsmall

/-- The full-curve case of Theorem 7.5 at tame level three. -/
theorem full_gonality_bound (n : ℕ) :
    (p-1)*((p^(n+1)).totient*principalIndex 3) ≤ 12*(p^2+1)*gonality K (T.positive n).functionField := by
  apply IgusaGonality.full_gonality_lower_bound (T.baseImage n) (T.oneVariable n) (Fact.out : p.Prime).two_le
    (T.baseImage_degree n)
  · rw [T.baseImage_gonality, gonality_base, IgusaLevelThreeBinary.principalIndex_three, mul_one, mul_comm (p-1)]
    exact Nat.mul_le_mul_left 12 (by nlinarith [Nat.sub_le p 1, Nat.le_mul_self p])
  exact fun _ _ h => (T.mem_baseImage n).mpr (corollary_7_4 T n h)

/-- The sharper half-degree bound given by the exact supersingular count at tame level three. -/
theorem totient_le_twice_gonality (n : ℕ) :
    (p^(n+1)).totient ≤ 2*gonality K (T.positive n).functionField := by
  obtain ⟨z,hz,hgon⟩ := exists_finrank_adjoin_eq_gonality (T.oneVariable n)
  by_cases hm : z ∈ T.baseImage n
  · have h := extensionDegree_mul_gonality_le_degree_of_mem _ hz hm
    rw [T.baseImage_degree, T.baseImage_gonality, gonality_base, mul_one, hgon] at h
    omega
  · have h := T.projection_degree n z (fun h => hm ((T.mem_baseImage n).mpr h))
    rw [supersingularCount, hgon] at h
    rwa [Nat.totient_prime_pow (Fact.out : p.Prime) (Nat.succ_pos n), Nat.succ_sub_one, mul_comm]

/-- Every intermediate unit quotient at tame level three has gonality between half of
its degree over the tame base and that degree. -/
theorem unitFixed_bounds (n : ℕ) (H : Subgroup (ZMod (p^(n+1)))ˣ) :
    H.index ≤ 2*gonality K (T.unitFixed n H) ∧ gonality K (T.unitFixed n H) ≤ H.index := by
  refine ⟨?_, by simpa only [gonality_base, mul_one] using T.unitFixed_gonality_upper n H⟩
  let _ : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hh := (totient_le_twice_gonality T n).trans (Nat.mul_le_mul_left 2 (T.unitFixed_gonality_lower n H))
  rw [← Mark.unit_card_mul_index n H, ← mul_assoc, mul_comm 2 (Nat.card H), mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh Nat.card_pos


/-- Both connected components actually admit the supersingular marking used to construct
the tower. The point on the tame modular scheme may be chosen arbitrarily. -/
theorem exists_mark_on_component (h3 : (3 : K) ≠ 0) (x : fullLevelScheme K 3) :
    ∃ M : Mark K p 3, connectedComponent M.point = connectedComponent x := by
  have hc := IgusaHesseComponent.card_supersingularCenters (p := p) h3 x
  have hp := (Fact.out : p.Prime).one_lt
  have hn : Nonempty (IgusaHesseComponent.SupersingularCenters (p := p) x) :=
    (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (IgusaHesseComponent.SupersingularCenters (p := p) x))).1
  obtain ⟨y,hy,s,α,hα⟩ := hn
  let M : Mark K p 3 := ⟨h3,le_rfl,⟨s,α⟩⟩
  have hm : M.point = y := hα
  exact ⟨M, hm ▸ (connectedComponent_eq hy).symm⟩


end
end IgusaLevelThreeGonality
