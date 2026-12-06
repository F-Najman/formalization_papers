import Lemma42GoodModel
import Lemma42AbelianModels
import Lemma42SubvarietyModel

/-! # Lemma 4.2 on a Henselian trait, starting from the original generic inclusion -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [PerfectField (IsLocalRing.ResidueField R)]
  {C : Scheme.{u}} (p : C ⟶ Spec (.of R))
  [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

local notation "sη" => Spec.algebraMap R K
local notation "s₀" => Spec.algebraMap R (IsLocalRing.ResidueField R)

attribute [local instance] degreeModel fullModel isClosedImmersion_goodModel_neutral
  hasPicardComponent_baseChange_degree

set_option backward.isDefEq.respectTransparency false in
/-- Construct the good reduction of the *given* subgroup and extend its given
inclusion. The generic marking is part of the output. -/
def modelOfInclusion (Aη : AbelianVariety K)
    (j : Grp.mk Aη.toOver ⟶ Grp.mk (picardComponent (pullback.fst sη p) 0))
    [IsClosedImmersion j.hom.hom.left] : ModelOfInclusion p Aη j := by
  let J := Grp.mk (picardComponent p 0)
  have : Smooth J.X.hom := (goodModel_picard_properties p).2.2.1
  have : IsProper J.X.hom := (goodModel_picard_properties p).2.1 0
  have : GeometricallyConnected J.X.hom := (goodModel_picard_properties p).2.2.2
  let e := jacobianFibreIso p sη
  let i := j ≫ e.hom
  have : IsIso e.hom.hom.hom.left := (Grp.forget _ ⋙ Over.forget _).map_isIso e.hom
  have : IsClosedImmersion i.hom.hom.left := inferInstanceAs
    (IsClosedImmersion (j.hom.hom.left ≫ e.hom.hom.hom.left))
  have red := exists_model_of_generic_subgroup (R := R) (K := K) J (Grp.mk Aη.toOver) i
  let B := red.choose
  have hb := red.choose_spec
  let B' : AbelianScheme (Spec (.of R)) := ⟨B.X, B.grp, hb.2.1, hb.1,
    geometricFibres_of_connected_group_fibres B.X.hom η[B.X].left (Over.w η[B.X]) hb.2.2.1⟩
  exact modelOfInclusionOfGoodReduction p Aη j B' hb.2.2.2.some

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The good curve, its degree-d point and its original generic abelian
subvariety suffice for all conclusions. The same marked model appears in the
kernel, the translated image, and the domain of the divisor family. -/
theorem lemma42_henselian
    (Aη : AbelianVariety K) (j : Grp.mk Aη.toOver ⟶ Grp.mk (picardComponent (pullback.fst sη p) 0))
    [IsClosedImmersion j.hom.hom.left]
    (d : ℕ) (x : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (pullback.fst sη p) (d : ℤ))
    (hd : d < geometricGonality (pullback.fst s₀ p))
    (hgen : Set.range ((j.hom.hom ≫ picardComponentι (pullback.fst sη p) 0) ≫
      (leftTranslation (x ≫ picardComponentι (pullback.fst sη p) (d : ℤ))).hom).left ⊆
      Set.range (baseChangedAbel p sη (d := d) (H := goodDivisorScheme p d) (goodDivisorRepresentative p d)).left) :
    ∃ M : ModelOfInclusion p Aη j, IsFinite (kernel (jacobianFibreHom p s₀ M.inclusion)).X.hom ∧
    ∃ a : 𝟙_ (Over (Spec (.of R))) ⟶ picardComponent p (d : ℤ),
      fibreSection sη a ≫ (picardDegreeComponentBaseChangeIso p sη (d : ℤ)).inv = x ∧
      let x₀ := fibreSection s₀ a ≫ (picardDegreeComponentBaseChangeIso p s₀ (d : ℤ)).inv
      let b := translatedReduction p s₀ M.inclusion (d := (d : ℤ)) x₀
      (∃ w, w ≫ baseChangedAbel p s₀ (d := d) (H := goodDivisorScheme p d)
        (goodDivisorRepresentative p d) = b) ∧ HasDivisorFamily (pullback.fst s₀ p) d b := by
  let M := modelOfInclusion p Aη j
  exact ⟨M, lemma42_of_marked_reduction p Aη j M d x hd hgen⟩

end
end Lemma42

#print axioms Lemma42.modelOfInclusion
#print axioms Lemma42.lemma42_henselian
