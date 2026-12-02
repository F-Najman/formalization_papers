import Lemma42ArithmeticGeneric
import Lemma42AbelHenselization
import Lemma42GoodModel
import DensityPicardDegreeComponentOpen
import DensityPicardClosedAbelToNeutral

/-! # Marked reduction after ordinary henselization of a good curve -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (IsLocalRing.ResidueField R)]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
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
local notation "qηₕ" => pullback.fst sηₕ pₕ
local notation "q₀ₕ" => pullback.fst s₀ₕ pₕ

local instance domain_hensel : IsDomain Rₕ := isDomain_henselTraitRing R
local instance dvr_hensel : IsDiscreteValuationRing Rₕ := isDiscreteValuationRing_henselTraitRing R
local instance perfect_residue_hensel : PerfectField κₕ :=
  PerfectField.of_ringEquiv (Henselization.residueFieldEquiv R).toRingEquiv
local instance algebra_hensel_fraction : Algebra K Kₕ := (henselFractionMap R K).toAlgebra

local instance henselDegree (n : ℤ) : HasPicardComponent pₕ n := degreeModel pₕ n
local instance henselFull : HasPicardScheme pₕ := fullModel pₕ
attribute [local instance] hasPicardComponent_baseChange_degree

theorem henselized_picardComponentClopen (n : ℤ) :
    IsClosedImmersion (picardComponentι pₕ n).left ∧
      IsOpenImmersion (picardComponentι pₕ n).left := by
  let Y := pullback (Spec.algebraMap R Rₕ) p
  let : Y.Over (Spec (.of Rₕ)) := ⟨pₕ⟩
  have : IsProper (Y ↘ Spec (.of Rₕ)) := inferInstanceAs (IsProper pₕ)
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of Rₕ)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 pₕ)
  have : GeometricallyIntegral (Y ↘ Spec (.of Rₕ)) := inferInstanceAs (GeometricallyIntegral pₕ)
  let : ∀ n : ℤ, HasPicardComponent (Y ↘ Spec (.of Rₕ)) n := henselDegree p
  let : HasPicardScheme (Y ↘ Spec (.of Rₕ)) := henselFull p
  obtain ⟨j, hj, hj'⟩ := Theorem11.exists_finite_pencil_goodModel (R := Rₕ) (X := Y)
  exact ⟨isClosedImmersion_picardComponentι_of_finite_to_projectiveLine j n,
    isOpenImmersion_picardComponentι_of_finite_to_projectiveLine j n⟩

local instance henselClosedNeutral : IsClosedImmersion (picardComponentι pₕ 0).left :=
  (henselized_picardComponentClopen p 0).1

theorem henselized_picardComponentFibreClopen {U : Scheme.{u}} (s : U ⟶ Spec (.of Rₕ)) (n : ℤ) :
    IsClosedImmersion (picardComponentι (pullback.fst s pₕ) n).left ∧
      IsOpenImmersion (picardComponentι (pullback.fst s pₕ) n).left := by
  have : IsClosedImmersion (picardComponentι pₕ n).left := (henselized_picardComponentClopen p n).1
  have : IsOpenImmersion (picardComponentι pₕ n).left := (henselized_picardComponentClopen p n).2
  exact isClopen_picardComponentι_of_baseChange pₕ s n

local instance henselGenericFull : HasPicardScheme qηₕ :=
  (picardSchemeBaseChangeRepresentableBy pₕ sηₕ).isRepresentable

local instance henselGenericWrappedFull : HasPicardScheme (Over.mk qηₕ).hom :=
  henselGenericFull p

variable [hKFull : HasPicardScheme (pullback.fst (Spec.algebraMap R K) p)]
  [hKDegree : HasPicardComponent (pullback.fst (Spec.algebraMap R K) p) 0]
  [hKClosed : IsClosedImmersion (picardComponentι (pullback.fst (Spec.algebraMap R K) p) 0).left]

local instance originalGenericWrappedFull : HasPicardScheme
    (Over.mk (pullback.fst (Spec.map (CommRingCat.ofHom (henselFractionMap R K))) qη)).hom :=
  (picardSchemeBaseChangeRepresentableBy qη (Spec.map (CommRingCat.ofHom (henselFractionMap R K)))).isRepresentable

/-- A good reduction principle supplies a model marked on the prescribed Henselized generic
inclusion. The marking data consumed by the argument are independent of how it is proved. -/
abbrev HenselizedInclusionModelPrinciple : Prop :=
  ∀ (A : AbelianVariety Kₕ) (j : Grp.mk A.toOver ⟶ Grp.mk (picardComponent qηₕ 0))
    [IsClosedImmersion j.hom.hom.left], Nonempty (ModelOfInclusion pₕ A j)

include hKFull hKDegree hKClosed in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Henselization of the original DVR preserves the specified generic inclusion and arbitrary
Picard point, and carries their marked special translate and family. -/
theorem exists_lemma42_henselized_marked_reduction
    (hModel : HenselizedInclusionModelPrinciple p)
    (A : AbelianVariety K) (j : Grp.mk A.toOver ⟶ Grp.mk (picardComponent qη 0))
    [IsClosedImmersion j.hom.hom.left] (d : ℕ) {H : Over (Spec (.of K))}
    (r : (relativeEffectiveCartierDegreeSubfunctor qη d).toFunctor.RepresentableBy H)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ picardScheme qη)
    (hd : d < geometricGonality (pullback.fst s₀ p))
    (hgen : Set.range ((j.hom.hom ≫ picardComponentι qη 0) ≫ (leftTranslation x).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism qη r).left) :
    let F := Over.pullback (Spec.algebraMap K Kₕ)
    let e := henselGenericCurveIso R K p
    let picardBase := picardSchemeBaseChangeIso qη (Spec.algebraMap K Kₕ)
    let P := picardSchemeSourceIso e
    ∃ (jₕ : Grp.mk (A.baseChange Kₕ).toOver ⟶ Grp.mk (picardComponent qηₕ 0))
      (xₕ : 𝟙_ (Over (Spec (.of Kₕ))) ⟶ picardComponent qηₕ (d : ℤ))
      (M : ModelOfInclusion pₕ (A.baseChange Kₕ) jₕ)
      (a : 𝟙_ (Over (Spec (.of Rₕ))) ⟶ picardComponent pₕ (d : ℤ)),
      IsClosedImmersion jₕ.hom.hom.left ∧
      jₕ.hom.hom ≫ picardComponentι qηₕ 0 =
        F.map (j.hom.hom ≫ picardComponentι qη 0) ≫ picardBase.inv ≫ P.hom ∧
      xₕ ≫ picardComponentι qηₕ (d : ℤ) =
        Functor.LaxMonoidal.ε F ≫ F.map x ≫ picardBase.inv ≫ P.hom ∧
      fibreSection sηₕ a ≫ (picardDegreeComponentBaseChangeIso pₕ sηₕ (d : ℤ)).inv = xₕ ∧
      IsFinite (kernel (jacobianFibreHom pₕ s₀ₕ M.inclusion)).X.hom ∧
      let x₀ₕ := fibreSection s₀ₕ a ≫ (picardDegreeComponentBaseChangeIso pₕ s₀ₕ (d : ℤ)).inv
      let b := translatedReduction pₕ s₀ₕ M.inclusion (d := (d : ℤ)) x₀ₕ
      (∃ w, w ≫ baseChangedAbel pₕ s₀ₕ (goodDivisorRepresentative pₕ d) = b) ∧
        HasDivisorFamily q₀ₕ d b := by
  let X := Over.mk qηₕ
  let e : X ≅ Over.mk (pullback.fst (Spec.algebraMap K Kₕ) qη) := henselGenericCurveIso R K p
  have : IsProper X.hom := inferInstanceAs (IsProper qηₕ)
  have : RelativeDimensionLE 1 X.hom := inferInstanceAs (RelativeDimensionLE 1 qηₕ)
  have : SmoothOfRelativeDimension 1 X.hom := inferInstanceAs (SmoothOfRelativeDimension 1 qηₕ)
  have : GeometricallyConnected X.hom := inferInstanceAs (GeometricallyConnected qηₕ)
  have : HasPicardScheme X.hom := (picardSchemeBaseChangeRepresentableBy pₕ sηₕ).isRepresentable
  have : HasPicardComponent X.hom 0 := hasPicardComponent_baseChange_degree pₕ sηₕ (n := 0)
  have : HasPicardComponent X.hom (d : ℤ) := hasPicardComponent_baseChange_degree pₕ sηₕ (n := d)
  have : IsClosedImmersion (picardComponentι X.hom 0).left := (henselized_picardComponentFibreClopen p sηₕ 0).1
  have : IsOpenImmersion (picardComponentι X.hom 0).left := (henselized_picardComponentFibreClopen p sηₕ 0).2
  have : IsClosedImmersion (picardComponentι X.hom (d : ℤ)).left := (henselized_picardComponentFibreClopen p sηₕ d).1
  let r' := relativeDivisorBaseChangeRepresentableBy pₕ sηₕ (goodDivisorRepresentative pₕ d)
  obtain ⟨jₕ, xₕ, hjₕ, hj, hx, h⟩ := exists_transport_generic_marked_translate qη r r' e A j x hgen
  have hd' : d < geometricGonality q₀ₕ := (henselSpecial_geometricGonality_eq R p).symm ▸ hd
  let M := (hModel (A.baseChange Kₕ) jₕ).some
  obtain ⟨hfin, a, ha, hW⟩ := lemma42_of_marked_reduction pₕ (A.baseChange Kₕ) jₕ M d xₕ hd' h
  exact ⟨jₕ, xₕ, M, a, hjₕ, hj, hx, ha, hfin, hW⟩

end
end Lemma42

#print axioms Lemma42.exists_lemma42_henselized_marked_reduction
