import Lemma42ArithmeticHensel
import Lemma42ArithmeticPicard
import Lemma42ArithmeticResiduePredicate

/-! # The marked arithmetic conclusion over the original residue field -/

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
  hasPicardComponent_baseChange_degree

local instance genericDegree (n : ℤ) : HasPicardComponent qη n :=
  (arithmeticFibrePicardModels p (k := K)).degree n

local instance genericFull : HasPicardScheme qη := (arithmeticFibrePicardModels p (k := K)).full

local instance genericNeutralClosed : IsClosedImmersion (picardComponentι qη 0).left :=
  (arithmeticFibrePicardModels p (k := K)).closed 0

local instance originalSpecialDegree (n : ℤ) : HasPicardComponent q₀ n :=
  (arithmeticFibrePicardModels p (k := κ)).degree n

local instance originalSpecialFull : HasPicardScheme q₀ := (arithmeticFibrePicardModels p (k := κ)).full

attribute [local instance] originalGenericWrappedFull

/-- Use a degree-divisor representative over the actual field of the chosen fibre. -/
def arithmeticDivisorScheme {k : Type u} [Field k] [PerfectField k] [Algebra R k] (d : ℕ) :
    Over (Spec (.of k)) := by
  letI := (arithmeticFibrePicardModels p (k := k)).divisor d
  exact (relativeEffectiveCartierDegreeSubfunctor (pullback.fst (Spec.algebraMap R k) p) d).toFunctor.reprX

/-- The arithmetic Abel map is induced by this effective-divisor representative. -/
def arithmeticDivisorRepresentative {k : Type u} [Field k] [PerfectField k] [Algebra R k] (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor (pullback.fst (Spec.algebraMap R k) p) d).toFunctor.RepresentableBy
      (arithmeticDivisorScheme p d) := by
  letI := (arithmeticFibrePicardModels p (k := k)).divisor d
  exact (relativeEffectiveCartierDegreeSubfunctor (pullback.fst (Spec.algebraMap R k) p) d).toFunctor.representableBy

local instance specialHenselFull : HasPicardScheme q₀ₕ :=
  (picardSchemeBaseChangeRepresentableBy pₕ s₀ₕ).isRepresentable

local instance originalSpecialWrappedFull : HasPicardScheme (Over.mk q₀).hom :=
  originalSpecialFull p

local instance scalarSpecialWrappedFull : HasPicardScheme (Over.mk (pullback.fst t q₀ₕ)).hom :=
  (picardSchemeBaseChangeRepresentableBy q₀ₕ t).isRepresentable

local instance originalSpecialWrappedProper : IsProper (Over.mk q₀).hom :=
  inferInstanceAs (IsProper q₀)

local instance originalSpecialWrappedDim : RelativeDimensionLE 1 (Over.mk q₀).hom :=
  inferInstanceAs (RelativeDimensionLE 1 q₀)

local instance originalSpecialWrappedSmooth : SmoothOfRelativeDimension 1 (Over.mk q₀).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 q₀)

local instance originalSpecialWrappedIntegral : GeometricallyIntegral (Over.mk q₀).hom :=
  inferInstanceAs (GeometricallyIntegral q₀)

local instance originalSpecialWrappedDegree (n : ℤ) : HasPicardComponent (Over.mk q₀).hom n :=
  originalSpecialDegree p n

set_option backward.isDefEq.respectTransparency false in
/-- The marked specialization over the original residue field of a homomorphism and
translated point on the henselized residue curve. -/
def ArithmeticResidueReduction (d : ℕ) {B : Grp (Over (Spec (.of κₕ)))}
    (i : B ⟶ Grp.mk (picardComponent q₀ₕ 0))
    (x : 𝟙_ (Over (Spec (.of κₕ))) ⟶ picardComponent q₀ₕ (d : ℤ)) : Prop :=
  TransportedResidueReduction q₀ₕ t (X := Over.mk q₀) (henselSpecialCurveIso R p).symm
    (d := d) (H₀ := arithmeticDivisorScheme p (k := κ) d)
    (arithmeticDivisorRepresentative p (k := κ) d) (B := B) i x

set_option backward.isDefEq.respectTransparency false in
/-- The arithmetic conclusion records the generic and residue markings together with the
finite scheme kernel and the actual effective Cartier divisor family. -/
def ArithmeticReduction
    (A : AbelianVariety K) (j : Grp.mk A.toOver ⟶ Grp.mk (picardComponent qη 0))
    (d : ℕ) (x : 𝟙_ (Over (Spec (.of K))) ⟶ picardScheme qη) : Prop :=
    let F := Over.pullback (Spec.algebraMap K Kₕ)
    let E := picardSchemeSourceIso (henselGenericCurveIso R K p)
    let P := picardSchemeBaseChangeIso qη (Spec.algebraMap K Kₕ)
    ∃ (jₕ : Grp.mk (A.baseChange Kₕ).toOver ⟶ Grp.mk (picardComponent qηₕ 0))
      (M : ModelOfInclusion pₕ (A.baseChange Kₕ) jₕ)
      (a : 𝟙_ (Over (Spec (.of Rₕ))) ⟶ picardComponent pₕ (d : ℤ)),
      IsClosedImmersion jₕ.hom.hom.left ∧
      jₕ.hom.hom ≫ picardComponentι qηₕ 0 =
        F.map (j.hom.hom ≫ picardComponentι qη 0) ≫ P.inv ≫ E.hom ∧
      (fibreSection sηₕ a ≫ (picardDegreeComponentBaseChangeIso pₕ sηₕ (d : ℤ)).inv) ≫
        picardComponentι qηₕ (d : ℤ) = Functor.LaxMonoidal.ε F ≫ F.map x ≫ P.inv ≫ E.hom ∧
      let i₀ₕ := jacobianFibreHom pₕ s₀ₕ M.inclusion
      let x₀ₕ := fibreSection s₀ₕ a ≫ (picardDegreeComponentBaseChangeIso pₕ s₀ₕ (d : ℤ)).inv
      ArithmeticResidueReduction p d i₀ₕ x₀ₕ

end
end Lemma42

#print axioms Lemma42.ArithmeticResidueReduction
#print axioms Lemma42.ArithmeticReduction
