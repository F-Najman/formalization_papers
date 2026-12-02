import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.FractionRing

namespace GonalityDensity

/-- Primes dominating the parameter domain give distinct closed points of
the finite generic fibre. Their contractions recover their original
membership conditions. -/
theorem generic_maximal_of_dominating_prime
    {R A C : Type*} [CommRing R] [IsDomain R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra A C]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors R)) C]
    [IsArtinianRing C] (p : Ideal A) [p.IsPrime]
    (hp : Function.Injective ((Ideal.Quotient.mk p).comp (algebraMap R A))) :
    let q := p.map (algebraMap A C)
    q.IsMaximal ∧ q.comap (algebraMap A C) = p := by
  intro q
  let S := Algebra.algebraMapSubmonoid A (nonZeroDivisors R)
  have hdis : Disjoint (S : Set A) (p : Set A) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxp
    obtain ⟨y,hy,rfl⟩ := hx
    have hz : (Ideal.Quotient.mk p).comp (algebraMap R A) y = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hxp
    have hn : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
    exact hn (hp (hz.trans (map_zero _).symm))
  have hq : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S C p inferInstance hdis
  refine ⟨IsArtinianRing.isMaximal_of_isPrime q,?_⟩
  exact IsLocalization.under_map_of_isPrime_disjoint S C inferInstance hdis

end GonalityDensity

#print axioms GonalityDensity.generic_maximal_of_dominating_prime
