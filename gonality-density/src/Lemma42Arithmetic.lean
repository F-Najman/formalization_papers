import Lemma42ArithmeticResidue

/-! # The specified reduction and divisor family over the original residue field -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (IsLocalRing.ResidueField R)]
  {K : Type u} [Field K] [PerfectField K] [Algebra R K] [IsFractionRing R K]
  {C : Scheme.{u}} (p : C ⟶ Spec (.of R))
  [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]

local notation "Rₕ" => henselTraitRing R
local notation "Kₕ" => FractionRing (henselTraitRing R)
local notation "κₕ" => IsLocalRing.ResidueField (henselTraitRing R)
local notation "κ" => IsLocalRing.ResidueField R
local notation "sη" => Spec.algebraMap R K
local notation "s₀" => Spec.algebraMap R κ
local notation "sηₕ" => Spec.algebraMap Rₕ Kₕ
local notation "s₀ₕ" => Spec.algebraMap Rₕ κₕ
local notation "pₕ" => pullback.fst (Spec.algebraMap R Rₕ) p
local notation "qη" => pullback.fst sη p
local notation "q₀" => pullback.fst s₀ p
local notation "qηₕ" => pullback.fst sηₕ pₕ
local notation "q₀ₕ" => pullback.fst s₀ₕ pₕ
local notation "t" => Iso.hom (henselResidueSpecIso R)

attribute [local instance] domain_hensel dvr_hensel perfect_residue_hensel algebra_hensel_fraction
  henselDegree henselFull henselClosedNeutral henselGenericFull henselGenericWrappedFull
  hasPicardComponent_baseChange_degree genericDegree genericFull genericNeutralClosed
  originalSpecialDegree originalSpecialFull originalGenericWrappedFull specialHenselFull
  originalSpecialWrappedFull scalarSpecialWrappedFull

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Lemma 4.2 on the original residue field. The model remains marked by the original
closed immersion and the integral Picard point specializes the originally supplied class.
The reduction homomorphism has finite scheme kernel, and its translate is induced by
an effective Cartier divisor family finite flat of degree `d`. -/
theorem exists_lemma42_arithmetic_marked_reduction
    (hModel : HenselizedInclusionModelPrinciple p)
    (A : AbelianVariety K) (j : Grp.mk A.toOver ⟶ Grp.mk (picardComponent qη 0))
    [IsClosedImmersion j.hom.hom.left] (d : ℕ)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ picardScheme qη)
    (hd : d < geometricGonality q₀)
    (hgen : Set.range ((j.hom.hom ≫ picardComponentι qη 0) ≫ (leftTranslation x).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism qη (arithmeticDivisorRepresentative p d)).left) :
    ArithmeticReduction p A j d x := by
  unfold ArithmeticReduction
  obtain ⟨jₕ, xₕ, M, a, hclosed, hj, hx, ha, hfin, hw, hFamily⟩ :=
    exists_lemma42_henselized_marked_reduction (K := K) p hModel A j d
      (H := arithmeticDivisorScheme p (k := K) d) (arithmeticDivisorRepresentative p d) x hd hgen
  have ha' := (congrArg (fun z ↦ z ≫ picardComponentι qηₕ (d : ℤ)) ha).trans hx
  refine ⟨jₕ, M, a, hclosed, hj, ha', ?_⟩
  exact arithmeticResidueReduction_of_marked p d (jacobianFibreHom pₕ s₀ₕ M.inclusion)
    (fibreSection s₀ₕ a ≫ (picardDegreeComponentBaseChangeIso pₕ s₀ₕ (d : ℤ)).inv) hd hfin hw

end
end Lemma42

#print axioms Lemma42.exists_lemma42_arithmetic_marked_reduction
