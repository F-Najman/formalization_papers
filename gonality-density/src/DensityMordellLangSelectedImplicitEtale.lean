import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.Unramified.Normal

/-! # Étaleness on the selected component from simple implicit relations -/

namespace GonalityDensity

/-- If each generator has an implicit relation with derivative invertible at
the selected prime, the actual localized algebra is formally unramified. -/
theorem isUnramifiedAt_of_implicit_generators
    {R A η : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : Ideal A) [p.IsPrime] (y : η → A)
    (hy : Algebra.adjoin R (Set.range y) = ⊤)
    (P : η → Polynomial R)
    (hP : ∀ j, Polynomial.aeval (y j) (P j) = 0)
    (hR : ∀ j, Polynomial.aeval (y j) (P j).derivative ∉ p) :
    Algebra.IsUnramifiedAt R p := by
  let B := Localization.AtPrime p
  let q := IsScalarTower.toAlgHom R A B
  change Algebra.FormallyUnramified R B
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro C _ _ I hI f g hfg
  let f' := f.comp q
  let g' := g.comp q
  have he : f' = g' := by
    apply AlgHom.ext_of_adjoin_eq_top hy
    rintro _ ⟨j, rfl⟩
    have hfgj := AlgHom.congr_fun hfg (q (y j))
    have hj : g' (y j) - f' (y j) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, sub_eq_zero]
      exact hfgj.symm
    have hsq : (g' (y j) - f' (y j)) ^ 2 = 0 := by
      apply Ideal.mem_bot.mp
      rw [← hI]
      exact Ideal.pow_mem_pow hj 2
    have hF : Polynomial.aeval (f' (y j)) (P j) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hP, map_zero]
    have hG : Polynomial.aeval (g' (y j)) (P j) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hP, map_zero]
    have hU : IsUnit (Polynomial.aeval (f' (y j)) (P j).derivative) := by
      rw [Polynomial.aeval_algHom_apply]
      exact (IsLocalization.map_units B
        (⟨Polynomial.aeval (y j) (P j).derivative, hR j⟩ : p.primeCompl)).map f
    have hh := Polynomial.aeval_add_of_sq_eq_zero (P j) (f' (y j))
      (g' (y j) - f' (y j)) hsq
    rw [add_sub_cancel, hF, hG, zero_add] at hh
    exact (sub_eq_zero.mp (hU.mul_right_eq_zero.mp hh.symm)).symm
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext p.primeCompl
  apply RingHom.ext
  intro a
  exact AlgHom.congr_fun he a

/-- With the normal-base local height inequality, the actual component is
étale at a point at which the selected implicit relations have simple roots. -/
theorem isEtaleAt_of_implicit_generators
    {R A η : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [Algebra.FiniteType R A]
    (p₀ : Ideal R) [p₀.IsPrime] (p : Ideal A) [p.IsPrime] [p.LiesOver p₀]
    [IsDomain (Localization.AtPrime p₀)] [IsIntegrallyClosed (Localization.AtPrime p₀)]
    (hheight : p₀.height ≤ p.height)
    (y : η → A) (hy : Algebra.adjoin R (Set.range y) = ⊤)
    (P : η → Polynomial R)
    (hP : ∀ j, Polynomial.aeval (y j) (P j) = 0)
    (hR : ∀ j, Polynomial.aeval (y j) (P j).derivative ∉ p) :
    Algebra.IsEtaleAt R p := by
  let : Algebra.IsUnramifiedAt R p := isUnramifiedAt_of_implicit_generators p y hy P hP hR
  exact Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le p₀ p hheight

/-- The selected finite integral chart is formally étale on the actual
principal open defined by the product of the implicit derivatives. Going down
from the normal base discharges the local height condition at every point. -/
theorem formallyEtale_away_product_implicit_derivatives
    {R A η : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra R A] [Module.Finite R A] [FaithfulSMul R A]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Fintype η]
    (y : η → A) (hy : Algebra.adjoin R (Set.range y) = ⊤)
    (P : η → Polynomial R)
    (hP : ∀ j, Polynomial.aeval (y j) (P j) = 0) :
    Algebra.FormallyEtale R
      (Localization.Away (∏ j, Polynomial.aeval (y j) (P j).derivative)) := by
  apply Algebra.basicOpen_subset_etaleLocus_iff.mp
  intro p hp
  let p₀ := p.asIdeal.comap (algebraMap R A)
  let : p₀.IsPrime := Ideal.IsPrime.comap (algebraMap R A)
  let : p.asIdeal.LiesOver p₀ := ⟨rfl⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  have hh : p₀.height ≤ p.asIdeal.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p₀ p.asIdeal]
    exact le_self_add
  have hprod : (∏ j, Polynomial.aeval (y j) (P j).derivative) ∉ p.asIdeal :=
    (PrimeSpectrum.mem_basicOpen _ _).mp hp
  have hR (j : η) : Polynomial.aeval (y j) (P j).derivative ∉ p.asIdeal := by
    intro hj
    exact hprod (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) hj)
  have : IsIntegrallyClosed (Localization.AtPrime p₀) :=
    isIntegrallyClosed_of_isLocalization _ p₀.primeCompl p₀.primeCompl_le_nonZeroDivisors
  exact isEtaleAt_of_implicit_generators p₀ p.asIdeal hh y hy P hP hR

#print axioms isUnramifiedAt_of_implicit_generators
#print axioms isEtaleAt_of_implicit_generators
#print axioms formallyEtale_away_product_implicit_derivatives

end GonalityDensity
