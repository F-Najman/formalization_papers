import Theorem13bCuspFormalModel
import TateCanonicalResidueRegularity

/-! Regularity after reduction of the actual arithmetic full-level formal Tate chart. -/

open AlgebraicGeometry CategoryTheory
open TauCeti Polynomial SectionFive.GoodPrime
open NajmanSupersingular.YOneModel
open scoped PowerSeries TensorProduct

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)
variable (C : Type) [CommRing C] [Algebra (DVR p) C] [Algebra (PrimeToLevelRing N) C]
  [IsDomain C] [IsLocalRing C] [IsRegularRing C]

local notation "A" => C⟦X⟧
local notation "B" => ArithmeticFullTateFormalRing N p hg hl C
local notation "u" => arithmeticFullTatePunctureToDisk N p hg hl C
private abbrev puncturedSections := Γ(arithmeticFullTatePuncture N p hg hl C, ⊤)
local notation "S" => puncturedSections N p hg hl C
local notation "q" => arithmeticFullTateFormalParameter N p hg hl C
local notation "Q" => Localization.Away q
local notation "k" => CuspCoefficients C

attribute [local instance] arithmeticFullTateFormalBaseAlgebra
attribute [local instance] arithmeticFullTateFormalPunctureAlgebra
local instance : Algebra A S := tateSectionsPowerSeriesAlgebra C u
local instance : Algebra A k⟦X⟧ := (cuspCoefficientReduction C).toAlgebra

/-- The arithmetic formal Tate chart itself, before taking its special fibre, is a product
of standard tame root charts. -/
theorem arithmeticFullTateFormalRing_has_tameCharts_of_integralClosure
    (hClosed : IsIntegralClosure B A Q)
    (ht : algebraMap (PrimeToLevelRing N) C = (algebraMap (DVR p) C).comp (coefficientMap p N hg))
    (ζ : Cˣ) (hζ : (cyclotomic N C).IsRoot (ζ : C)) :
    IsFiniteProductOfStandardTameCovers A B PowerSeries.X := by
  obtain ⟨e⟩ := arithmeticFullTateFormalRing_localization_algEquiv N p hg hl C ht
  let : Algebra B S := (e.toRingHom.comp (algebraMap B Q)).toAlgebra
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  have hC : IsIntegralClosure B A S := by
    refine ⟨e.injective.comp hClosed.algebraMap_injective, fun {x} ↦ ?_⟩
    have he : IsIntegral A x ↔ IsIntegral A (e.symm x) :=
      (isIntegral_algHom_iff e.symm.toAlgHom e.symm.injective).symm
    rw [he, hClosed.isIntegral_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change e (algebraMap B Q y) = x
      rw [hy, AlgEquiv.apply_symm_apply]
    · rintro ⟨y, hy⟩
      refine ⟨y, e.injective ?_⟩
      change algebraMap B S y = e (e.symm x)
      rw [hy, AlgEquiv.apply_symm_apply]
  have hNorm := arithmeticFullTateIntegralClosure_has_tameCharts N p hg hl C ht ζ hζ
  exact hNorm.of_algEquiv (IsIntegralClosure.equiv A (integralClosure A S) S B)

/-- Reducing the actual arithmetic full-level formal Tate chart gives a regular ring. -/
theorem arithmeticFullTateFormal_specialRing_regular_of_integralClosure
    (hClosed : IsIntegralClosure B A Q)
    (ht : algebraMap (PrimeToLevelRing N) C = (algebraMap (DVR p) C).comp (coefficientMap p N hg))
    (ζ : Cˣ) (hζ : (cyclotomic N C).IsRoot (ζ : C)) :
    IsRegularRing (k⟦X⟧ ⊗[A] B) := by
  have h := (arithmeticFullTateFormalRing_has_tameCharts_of_integralClosure N p hg hl C hClosed ht ζ hζ).baseChange k⟦X⟧
  have hX : algebraMap A k⟦X⟧ PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
  rw [hX] at h
  exact isRegularRing_of_finiteProductTameCuspCharts k _ h

#print axioms arithmeticFullTateFormalRing_has_tameCharts_of_integralClosure
#print axioms arithmeticFullTateFormal_specialRing_regular_of_integralClosure

end
end Theorem13
