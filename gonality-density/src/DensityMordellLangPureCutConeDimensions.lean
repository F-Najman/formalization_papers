import DensityMordellLangPureComponentCut
import Mathlib.RingTheory.GradedAlgebra.Radical

namespace GonalityDensity

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A minimal prime over a homogeneous cut ideal is homogeneous. -/
theorem isHomogeneous_minimalPrime_of_homogeneous
    {k σ : Type*} [Field k] {I p : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (hp : p ∈ I.minimalPrimes) :
    p.IsHomogeneous (homogeneousSubmodule σ k) := by
  let G := homogeneousSubmodule σ k
  let q := (p.homogeneousCore G).toIdeal
  have hq : q.IsPrime := hp.isPrime.homogeneousCore
  have hqp : q ≤ p := p.toIdeal_homogeneousCore_le G
  have hIq : I ≤ q := by
    rw [← hI.toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono G hp.le
  have e : q = p := hqp.antisymm (hp.2 ⟨hq,hIq⟩ hqp)
  rw [← e]
  exact (p.homogeneousCore G).isHomogeneous

/-- The expected height of a polynomial-ring prime determines the dimension
of its affine cone quotient. -/
theorem cone_dimension_of_height
    {k σ : Type*} [Field k] [Fintype σ] (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    {s r : ℕ} (h : p.height = s) (hs : s+r = Fintype.card σ) :
    ringKrullDim (MvPolynomial σ k ⧸ p) = r := by
  obtain ⟨r',_,hr',_⟩ := exists_mixedSlice_weighted_coordinates p (fun _ ↦ (0 : Fin 1))
  have ht := p.height_add_ringKrullDim_quotient_of_finiteType k
  rw [h,hr',MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_eq_fintype_card] at ht
  have he : s+r' = Fintype.card σ := by exact_mod_cast ht
  have hrr : r' = r := by omega
  simpa only [hrr] using hr'

/-- The dimension of a proper ideal quotient is the common dimension of
its minimal-prime quotients. -/
theorem cone_dimension_of_pure_minimalPrimes
    {R : Type*} [CommRing R] (I : Ideal R) {r : ℕ} (p : Ideal R)
    (hp : p ∈ I.minimalPrimes) (h : ∀ q ∈ I.minimalPrimes, ringKrullDim (R ⧸ q) = r) :
    ringKrullDim (R ⧸ I) = r := by
  apply le_antisymm _ ((h p hp).symm.le.trans
    (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hp.le) (Ideal.Quotient.factor_surjective hp.le)))
  rw [ringKrullDim_quotient,Order.krullDim]
  apply sSup_le
  rintro _ ⟨l,rfl⟩
  have hl := Order.LTSeries.length_le_krullDim l
  rw [← ringKrullDim_quotient] at hl
  obtain ⟨a,ha,hd⟩ := PrimeSpectrum.exists_le_and_le_ringKrullDim_quotient hl
  obtain ⟨q,hq,hqa⟩ := Ideal.exists_minimalPrimes_le ha
  have hm := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hqa) (Ideal.Quotient.factor_surjective hqa)
  exact hd.trans (hm.trans_eq (h q hq))

end GonalityDensity

#print axioms GonalityDensity.isHomogeneous_minimalPrime_of_homogeneous
#print axioms GonalityDensity.cone_dimension_of_height
#print axioms GonalityDensity.cone_dimension_of_pure_minimalPrimes
