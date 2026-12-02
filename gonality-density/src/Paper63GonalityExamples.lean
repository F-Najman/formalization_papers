import SectionThreeRemark35
import Remark35ComplexSharp

/-! # Exact rational and complex gonalities of the curves X₁(25n) in the introduction -/

open TauCeti TauCeti.RiemannSurface CongruenceSubgroup Theorem12
open scoped MatrixGroups

namespace Paper63
noncomputable section

abbrev analyticGonality (Γ : Subgroup SL(2, ℤ)) :=
  gonality ℂ (MeromorphicFunction (analyticCurve Γ))

/-- On these levels the rational curve and the compactified Riemann surface have
the same gonality, equal to one sixtieth of the projective index. -/
theorem gonality_25_mul {n : ℕ} (hn : 0 < n) (h6 : ¬ 6 ∣ n) :
    (gonality ℚ (SectionFive.curve (25*n) (by omega)).functionField : ℚ) =
      (modularIndex (Gamma1 (25*n)) : ℚ) / 60 ∧
    (analyticGonality (Gamma1 (25*n)) : ℚ) =
      (modularIndex (Gamma1 (25*n)) : ℚ) / 60 := by
  refine ⟨Remark35.rational_gonality hn h6, ?_⟩
  have h : ¬ 6 ∣ 25*n := fun h ↦ h6 (((by decide : Nat.Coprime 6 25).dvd_mul_left).mp h)
  exact Remark35Complex.remark35_complex (Gamma_le_Gamma1 (25*n)) h
    (Remark35DiamondGroup.level_le n) _ Remark35DiamondGroup.conjugacy

/-- The levels in the introduction, indexed by the multiplier n in 25n. -/
def gonalityExamples : List (ℕ × ℕ) :=
  [(1,5), (2,15), (3,40), (4,60), (5,125), (7,240), (8,240), (9,360), (10,375)]

private theorem example_index (n d : ℕ) (h : (n,d) ∈ gonalityExamples) :
    0 < n ∧ ¬ 6 ∣ n ∧ (modularIndex (Gamma1 (25*n)) : ℚ) / 60 = d := by
  have hpos : 0 < n := by
    by_contra! hle
    obtain rfl : n = 0 := by omega
    simp [gonalityExamples] at h
  have hN : 4 ≤ 25*n := by omega
  rw [← TheoremTwelve.gammaOneJordanIndex_eq_modularIndex _ hN,
    TheoremTwelve.gammaOneJordanIndex, ArithmeticFunction.jordanTotient_eq_prod 2 (by omega : 25*n ≠ 0)]
  have primePow (q e : ℕ) (hq : q.Prime) (he : e ≠ 0) :
      (q^e).primeFactors = {q} := Nat.primeFactors_prime_pow he hq
  rw [Nat.primeFactors_mul (by decide : 25 ≠ 0) hpos.ne',
    show (25 : ℕ).primeFactors = {5} from primePow 5 2 (by decide) (by decide)]
  have h10 : (10 : ℕ).primeFactors = {2,5} := by
    rw [show (10 : ℕ) = 2*5 from rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, (by decide : Nat.Prime 5).primeFactors]
    decide
  simp only [gonalityExamples, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals norm_num [Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
    (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 7).primeFactors,
    show (4 : ℕ).primeFactors = {2} from primePow 2 2 (by decide) (by decide),
    show (8 : ℕ).primeFactors = {2} from primePow 2 3 (by decide) (by decide),
    show (9 : ℕ).primeFactors = {3} from primePow 3 2 (by decide) (by decide),
    h10,
    Finset.prod_insert]

/-- Both gonalities at each of the nine tabulated levels, including X₁(25). -/
theorem gonality_examples {n d : ℕ} (h : (n,d) ∈ gonalityExamples) :
    ∃ hn : 0 < n,
      gonality ℚ (SectionFive.curve (25*n) (by omega)).functionField = d ∧
      analyticGonality (Gamma1 (25*n)) = d := by
  obtain ⟨hn,h6,hi⟩ := example_index n d h
  obtain ⟨hq,hc⟩ := gonality_25_mul hn h6
  exact ⟨hn, Nat.cast_inj.mp (hq.trans hi), Nat.cast_inj.mp (hc.trans hi)⟩

end
end Paper63

#print axioms Paper63.gonality_examples
