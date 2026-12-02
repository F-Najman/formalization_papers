import ModularJLineFinite
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.RingTheory.Etale.IndEtale.Normal
import TauCeti.RingTheory.Henselian.FiniteDecomposition
import TauCeti.RingTheory.LocalRing.Localization
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.IndEtale
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Normality of the arithmetic modular infinity chart after strict henselization

The checked canonical normalization remains normal after strict henselizing the
infinity chart at its characteristic-three point. This comparison uses ind-étale
base change and does not require normality to commute with an arithmetic completion.
-/

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

universe u

private theorem normal_localizations_indEtale_baseChange {A B S : Type u}
    [CommRing A] [CommRing B] [CommRing S] [Algebra A B] [Algebra A S] [Algebra.IndEtale A S]
    (hB : ∀ p : Ideal B, ∀ [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (B ⊗[A] S)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let C := B ⊗[A] S
  let L := Localization.AtPrime q
  have : Algebra.IndEtale B C := Algebra.IndEtale.baseChange B
  have : Algebra.IndEtale C L := Algebra.IndEtale.of_isLocalization q.primeCompl
  have : Algebra.IndEtale B L := Algebra.IndEtale.comp (R := B) (S := C) L
  have he : (IsLocalRing.maximalIdeal L).under B = q.under B := by
    rw [← Ideal.under_under (B := C), Localization.AtPrime.under_maximalIdeal]
  have transport (p : Ideal B) [p.IsPrime] (hp : p = q.under B) :
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
    subst hp
    exact hB _
  obtain ⟨_, _⟩ := transport ((IsLocalRing.maximalIdeal L).under B) he
  exact ⟨Algebra.IndEtale.isDomain_of_isLocalRing B L,
    Algebra.IndEtale.isIntegrallyClosed_of_isLocalRing B L⟩

noncomputable section

variable (N : ℕ) [NeZero N]

abbrev infinityPolynomialRing := Polynomial (PrimeToLevelRing N)

abbrev modularInfinityChart : Scheme := pullback (modularNormalizationToJLine N)
  (projectiveLine.polynomialChartι (PrimeToLevelRing N) 1)

abbrev modularInfinityChartStructure : modularInfinityChart N ⟶ Spec (.of (infinityPolynomialRing N)) :=
  pullback.snd _ _

abbrev modularInfinityChartRing : Type := Γ(modularInfinityChart N, ⊤)

instance modularInfinityChartRing_algebra : Algebra (infinityPolynomialRing N) (modularInfinityChartRing N) :=
  (modularInfinityChartStructure N).sectionsAlgebra ⊤

instance modularInfinityChartRing_module :
    Module (infinityPolynomialRing N) (modularInfinityChartRing N) :=
  (modularInfinityChartRing_algebra N).toModule

/-- The field-valued point with inverse j equal to zero in characteristic three. -/
def infinityPolynomialAtThree (hN3 : (N : ZMod 3) ≠ 0) : infinityPolynomialRing N →+* ZMod 3 :=
  Polynomial.eval₂RingHom (IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom (ZMod 3))
    (by simpa only [map_natCast] using hN3.isUnit)) 0

abbrev strictHenselArithmeticInfinity (hN3 : (N : ZMod 3) ≠ 0) :=
  let Ω := AlgebraicClosure (ZMod 3)
  letI : Algebra (infinityPolynomialRing N) Ω :=
    ((algebraMap (ZMod 3) Ω).comp (infinityPolynomialAtThree N hN3)).toAlgebra
  TauCeti.StrictHenselization.algebra (infinityPolynomialRing N) Ω

/-- The actual finite canonical arithmetic normalization is normal on the strict-henselian
infinity chart at the characteristic-three point. -/
theorem modularStrictHenselArithmeticInfinity_normal (hN : 4 ≤ N) (hN3 : (N : ZMod 3) ≠ 0) :
    let Ω := AlgebraicClosure (ZMod 3)
    letI : Algebra (infinityPolynomialRing N) Ω :=
    ((algebraMap (ZMod 3) Ω).comp (infinityPolynomialAtThree N hN3)).toAlgebra
    IsNormalScheme (Spec (.of (modularInfinityChartRing N ⊗[infinityPolynomialRing N]
      TauCeti.StrictHenselization.algebra (infinityPolynomialRing N) Ω))) := by
  let Ω := AlgebraicClosure (ZMod 3)
  let : Algebra (infinityPolynomialRing N) Ω :=
    ((algebraMap (ZMod 3) Ω).comp (infinityPolynomialAtThree N hN3)).toAlgebra
  let A := infinityPolynomialRing N
  let B := modularInfinityChartRing N
  let S : Type := TauCeti.StrictHenselization.algebra A Ω
  change IsNormalScheme (Spec (.of (B ⊗[A] S)))
  have : IsNormalScheme (normalizedModularJLine N) := normalizedModularJLine_normal N hN
  let p : modularInfinityChart N ⟶ normalizedModularJLine N := pullback.fst _ _
  have : IsOpenImmersion p := inferInstance
  have : IsNormalScheme (modularInfinityChart N) := IsNormalScheme.of_isOpenImmersion p
  have : IsAffine (modularInfinityChart N) := isAffine_of_isAffineHom (modularInfinityChartStructure N)
  have hB : IsNormalScheme (Spec (.of B)) :=
    IsNormalScheme.of_isOpenImmersion (modularInfinityChart N).isoSpec.inv
  apply (isNormalScheme_Spec_iff_forall_localization _).mpr
  exact normal_localizations_indEtale_baseChange (A := A) (B := B) (S := S)
    ((isNormalScheme_Spec_iff_forall_localization _).mp hB)

/-- The affine infinity chart is finite over the inverse-j polynomial chart. -/
theorem modularInfinityChartRing_finite (hN : 4 ≤ N) :
    Module.Finite (infinityPolynomialRing N) (modularInfinityChartRing N) := by
  have := modularNormalizationToJLine_isFinite N hN
  let f := modularInfinityChartStructure N
  have : IsFinite f := inferInstance
  apply f.moduleFinite_appTop
  rw [Scheme.Hom.algebraMap_sections]
  exact congrArg (fun g : Γ(Spec (.of (infinityPolynomialRing N)), ⊤) ⟶
    Γ(modularInfinityChart N, ⊤) ↦ ((Scheme.ΓSpecIso (.of (infinityPolynomialRing N))).inv ≫ g).hom)
    (f.app_eq_appLE (U := ⊤)).symm

/-- The actual characteristic-three strict-henselian infinity chart decomposes into
finitely many henselian normal local domains. -/
theorem modularStrictHenselArithmeticInfinity_factors (hN : 4 ≤ N) (hN3 : (N : ZMod 3) ≠ 0) :
    let A := infinityPolynomialRing N
    let S := strictHenselArithmeticInfinity N hN3
    let T := S ⊗[A] modularInfinityChartRing N
    ∃ (ι : Type) (_ : Finite ι) (J : ι → Ideal T),
      (∀ i, HenselianLocalRing (T ⧸ J i) ∧
        IsDomain (T ⧸ J i) ∧ IsIntegrallyClosed (T ⧸ J i)) ∧
      Nonempty (T ≃ₐ[S] ∀ i, T ⧸ J i) := by
  let Ω := AlgebraicClosure (ZMod 3)
  let A := infinityPolynomialRing N
  let : Algebra A Ω :=
    ((algebraMap (ZMod 3) Ω).comp (infinityPolynomialAtThree N hN3)).toAlgebra
  let B := modularInfinityChartRing N
  let S : Type := TauCeti.StrictHenselization.algebra A Ω
  let T := S ⊗[A] B
  change ∃ (ι : Type) (_ : Finite ι) (J : ι → Ideal T),
    (∀ i, HenselianLocalRing (T ⧸ J i) ∧
      IsDomain (T ⧸ J i) ∧ IsIntegrallyClosed (T ⧸ J i)) ∧
    Nonempty (T ≃ₐ[S] ∀ i, T ⧸ J i)
  have : Module.Finite A B := modularInfinityChartRing_finite N hN
  have : Module.Finite S T := Module.Finite.base_change A S B
  obtain ⟨ι, hι, J, hJ, ⟨e⟩⟩ :=
    HenselianLocalRing.exists_algEquiv_pi_henselianLocalRing (R := S) T
  refine ⟨ι, hι, J, fun i ↦ ?_, ⟨e⟩⟩
  let D (j : ι) := T ⧸ J j
  let ProductRing := ∀ j, D j
  let r : ProductRing ≃+* B ⊗[A] S :=
    e.symm.toRingEquiv.trans (Algebra.TensorProduct.comm A S B).toRingEquiv
  have : IsNormalScheme (Scheme.Spec.obj (.op (CommRingCat.of (B ⊗[A] S)))) :=
    modularStrictHenselArithmeticInfinity_normal N hN hN3
  have hProductRing : IsNormalScheme (Spec (.of ProductRing)) := IsNormalScheme.of_isOpenImmersion
    (Scheme.Spec.mapIso r.toCommRingCatIso.op).inv
  have : HenselianLocalRing (D i) := hJ i
  let m := IsLocalRing.maximalIdeal (D i)
  let p := m.comap (Pi.evalRingHom D i)
  obtain ⟨hDomain, hClosed⟩ := (isNormalScheme_Spec_iff_forall_localization _).mp hProductRing p
  let locEquiv : Localization.AtPrime p ≃+* Localization.AtPrime m :=
    RingEquiv.ofBijective (Localization.AtPrime.mapPiEvalRingHom m)
      (Localization.AtPrime.mapPiEvalRingHom_bijective m)
  let E : D i ≃+* Localization.AtPrime p :=
    (IsLocalRing.algEquivLocalizationAtMaximalIdeal S (D i)).toRingEquiv.trans locEquiv.symm
  exact ⟨hJ i, E.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv E.symm⟩

#print axioms modularStrictHenselArithmeticInfinity_normal
#print axioms modularInfinityChartRing_finite
#print axioms modularStrictHenselArithmeticInfinity_factors

end
end NajmanSupersingular.YOneModel
