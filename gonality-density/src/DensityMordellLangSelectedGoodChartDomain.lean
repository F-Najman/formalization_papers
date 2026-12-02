import DensityMordellLangGeometricChartTensorDomain
import DensityMordellLangSelectedChartSmoothPoint
import DensityMordellLangSelectOriginalProjectionChart
import DensityMordellLangActualProjectionChartInput

open AlgebraicGeometry MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The good chart data certify integrality of the exact chart tensor used for
the auxiliary numerator and Taylor evaluation. -/
theorem isDomain_selectedGoodChartTensor
    {k : Type u} [Field k] [NumberField k] {m : ℕ}
    (n : Fin m → ℕ) {α : Fin m → Type u} [∀ i, Fintype (α i)]
    (I : ∀ i, HomogeneousIdeal (homogeneousSubmodule (α i) k))
    [∀ i, (I i).toIdeal.IsPrime]
    (M : ∀ i, Fin (n i+1) → α i → ℕ) (j : ∀ i, Fin (n i+1)) :
    let g i := gradedPolynomialProjection (I i) (fun u l => (M i u l : k))
    let f i := g i (normalizedProjectionDenominator (j i) 1)
    let A i := projectionSourceChart (g i) (j i) 1
    let ρ i := projectionChartCoordinateHom (g i) (j i) 1 one_ne_zero
    letI : ∀ i, Algebra (MvPolynomial (Fin (n i)) k) (A i) := fun i => (ρ i).toAlgebra
    letI : ∀ i, Algebra k (A i) := fun i => ((ρ i).comp MvPolynomial.C).toAlgebra
    (∀ i, f i ≠ 0) → (∀ i, (ρ i).Finite) →
    ∀ (v : ∀ i, A i) (χ : ∀ i, A i →ₐ[k] k),
    (∀ i, χ i (v i) ≠ 0) →
    (∀ i, Algebra.FormallyEtale (MvPolynomial (Fin (n i)) k) (Localization.Away (v i))) →
    IsDomain (finFieldTensor k m (fun i => CommAlgCat.of k (A i))) := by
  intro g f A ρ hf hρ v χ hχ hEt
  letI : ∀ i, Algebra (MvPolynomial (Fin (n i)) k) (A i) := fun i => (ρ i).toAlgebra
  letI : ∀ i, Algebra k (A i) := fun i => ((ρ i).comp MvPolynomial.C).toAlgebra
  letI : ∀ i, SMul k (A i) := fun i => ((ρ i).comp MvPolynomial.C).toAlgebra.toSMul
  letI : ∀ i, SMul (MvPolynomial (Fin (n i)) k) (A i) := fun i => (ρ i).toAlgebra.toSMul
  letI : ∀ i, IsScalarTower k (MvPolynomial (Fin (n i)) k) (A i) :=
    fun _ => IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : ∀ i, IsDomain (A i) := fun i => isDomain_projectionSourceChart (g i) (j i) 1 (hf i)
  letI : ∀ i, Module.Finite (MvPolynomial (Fin (n i)) k) (A i) :=
    fun i => RingHom.finite_algebraMap.mp (hρ i)
  apply isDomain_finFieldTensor_of_geometricallyIntegral_spec m (fun i => CommAlgCat.of k (A i))
  · intro i
    exact geometricallyIntegral_spec_of_polynomial_formallyEtaleAway (v i) (χ i) (hχ i) (hEt i)
  · intro i
    have : Algebra.FiniteType k (A i) := Algebra.FiniteType.trans
      (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin (n i)) k)) inferInstance
    change LocallyOfFiniteType (Spec.algebraMap k (A i))
    rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

#print axioms isDomain_selectedGoodChartTensor

end GonalityDensity
