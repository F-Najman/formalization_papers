import SectionFiveTheorem14
import SectionFiveDyadicSporadic
import SectionFiveNonCM

/-! # The complete fibres and the non-CM example in Section 5 -/

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry SporadicLifts GonalityIsogenyClass
namespace SectionFive
noncomputable section

private theorem h37 : 4 ≤ 37 := by decide

/-- At every admissible level the fibre of any closed sextic point is nonempty,
and consists entirely of sporadic points. -/
theorem theorem14_fibres (x : curve37) (hc : IsClosed ({x} : Set _))
    (hx : (curve37 ↘ Spec (.of ℚ)).residueDegree x = 6)
    (k : ℕ) (hk : 0 < k) (h30 : ¬30 ∣ 37*k) :
    (∃ y : curve (37*k) (by omega), forgetLevel 37 k h37 hk y = x) ∧
    ∀ y : curve (37*k) (by omega), forgetLevel 37 k h37 hk y = x →
      IsSporadic (curve (37*k) (by omega) ↘ Spec (.of ℚ)) y :=
  ⟨(surjective_of_isDominant_of_isClosed_range (forgetLevel 37 k h37 hk)
    (forgetLevel 37 k h37 hk).isClosedMap.isClosed_range).1 x, theorem14 hk h30 x hc hx⟩

/-- The non-CM sextic example itself and all its admissible lifts. -/
theorem sexticPoint_all_sporadic :
    IsSporadic (curve37 ↘ Spec (.of ℚ)) sexticPoint ∧
    ∀ k (hk : 0 < k), ¬30 ∣ 37*k →
      (∃ y : curve (37*k) (by omega), forgetLevel 37 k h37 hk y = sexticPoint) ∧
      ∀ y : curve (37*k) (by omega), forgetLevel 37 k h37 hk y = sexticPoint →
        IsSporadic (curve (37*k) (by omega) ↘ Spec (.of ℚ)) y :=
  ⟨curve37_sporadic _ sexticPoint_closed sexticPoint_degree.le,
    theorem14_fibres _ sexticPoint_closed sexticPoint_degree⟩

/-- Theorem 1.3(a) at all three auxiliary primes in the normalization J₂(N) = 2D_N. -/
theorem theorem13a_small_primes (N : ℕ) (hN : 4 ≤ N) (p : ℕ)
    (hp : p ∈ ({2,3,5} : Finset ℕ)) (good : ¬p ∣ N) :
    DensityBound (curve N hN ↘ Spec (.of ℚ)) ((p-1)*primitiveCount N) (24*(p+1)^2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · simpa only [show 2-1 = 1 by decide, one_mul, show 24*(2+1)^2 = 216 by decide]
      using theorem13a_at_two N hN good
  · intro d hd
    exact theorem13a_at_three N hN good d (by norm_num at hd; omega)
  · intro d hd
    exact theorem13a_at_five N hN good d (by norm_num at hd; omega)

end
end SectionFive

#print axioms SectionFive.theorem13a_small_primes
#print axioms SectionFive.theorem14_fibres
#print axioms SectionFive.sexticPoint_all_sporadic
#print axioms SectionFive.nonCM_of_j_eq_neg9317
