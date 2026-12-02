import TateKummerAtThreeCoefficients
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Regularity of the actual characteristic-three formal cusp algebra
-/

open AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry
open scoped PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

private theorem regularRing_pi_of_finite {ι : Type} [Fintype ι] (S : ι → Type)
    [∀ i, CommRing (S i)] [∀ i, IsRegularRing (S i)] : IsRegularRing (∀ i, S i) := by
  let T := CommRingCat.of (∀ i, S i)
  have : IsNoetherianRing T := inferInstance
  apply (isRegularRing_iff_isRegularLocalRing_stalk_Spec T).mpr
  intro x
  obtain ⟨i, y, rfl⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq x
  let f : Spec (.of (S i)) ⟶ Spec T := Spec.map (CommRingCat.ofHom (Pi.evalRingHom S i))
  change IsRegularLocalRing ((Spec T).presheaf.stalk (f y))
  have : IsOpenImmersion f := inferInstanceAs
    (IsOpenImmersion (Spec.map (CommRingCat.ofHom (Pi.evalRingHom S i))))
  have : IsRegularRing (CommRingCat.of (S i)) := inferInstanceAs (IsRegularRing (S i))
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion f y).mpr (isRegularLocalRing_stalk_Spec (CommRingCat.of (S i)) y)

/-- A finite product of standard tame root charts over a field is a regular ring. -/
theorem isRegularRing_of_finiteProductTameCuspCharts (k : Type) [Field k] (C : Type)
    [CommRing C] [Algebra k⟦X⟧ C]
    (h : IsFiniteProductOfStandardTameCovers k⟦X⟧ C (PowerSeries.X : k⟦X⟧)) :
    IsRegularRing C := by
  obtain ⟨ι, _, e, he, _, ⟨f⟩⟩ := h
  have (i : ι) : IsRegularLocalRing (cuspRootCover k (e i)) :=
    cuspRootCover_isRegularLocalRing_field k (Nat.ne_of_gt (he i))
  have (i : ι) : IsRegularRing (cuspRootCover k (e i)) := inferInstance
  have : IsRegularRing (∀ i : ι, cuspRootCover k (e i)) := regularRing_pi_of_finite _
  exact IsRegularRing.of_ringEquiv f.symm.toRingEquiv

/-- The actual full canonical formal chart over the cyclotomic residue field above three is
a regular ring, so every formal cusp stalk after this residue extension is regular. -/
theorem tateCanonicalFormalRing_cyclotomicResidue_isRegular (N : ℕ) [NeZero N]
    (p : Ideal (cyclotomicTateCoefficients N)) [p.IsPrime]
    (hN : 4 ≤ N) (hEven : 2 ∣ N) (hp : (3 : cyclotomicTateCoefficients N) ∈ p) :
    let R := Localization.AtPrime p
    let _ : Algebra (PrimeToLevelRing N) R :=
      tateCoefficientLocalizationAlgebra N (cyclotomicTateCoefficients N) p.primeCompl
    let k := IsLocalRing.ResidueField R
    let _ : Algebra (PrimeToLevelRing N) k :=
      ((IsLocalRing.residue R).comp (algebraMap (PrimeToLevelRing N) R)).toAlgebra
    IsRegularRing (TateCanonicalFormalRing N k) := by
  let R := Localization.AtPrime p
  let _ : Algebra (PrimeToLevelRing N) R :=
    tateCoefficientLocalizationAlgebra N (cyclotomicTateCoefficients N) p.primeCompl
  let k := IsLocalRing.ResidueField R
  let _ : Algebra (PrimeToLevelRing N) k :=
    ((IsLocalRing.residue R).comp (algebraMap (PrimeToLevelRing N) R)).toAlgebra
  let _ : Algebra k⟦X⟧ (TateCanonicalFormalRing N k) := tateCanonicalFormalBaseAlgebra N k
  exact isRegularRing_of_finiteProductTameCuspCharts k (TateCanonicalFormalRing N k)
    (tateCanonicalFormalRing_cyclotomicResidue_has_tameCharts N p hN hEven hp).2

#print axioms isRegularRing_of_finiteProductTameCuspCharts
#print axioms tateCanonicalFormalRing_cyclotomicResidue_isRegular

end
end NajmanSupersingular.YOneModel
