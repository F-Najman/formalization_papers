import Lemma42Translate
import Lemma42Picard
import Lemma42AbelFamily
import Lemma42AbelRepresentative

/-! # The degree-d translate and its divisor family on the specified reduction -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

set_option maxHeartbeats 2000000

variable {S U C : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Sections pulled back along the base commute with maps of the original schemes. -/
theorem fibreSection_comp (s : U ⟶ S) {V W : Over S} (a : 𝟙_ (Over S) ⟶ V) (b : V ⟶ W) :
    fibreSection s (a ≫ b) = fibreSection s a ≫ (Over.pullback s).map b := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [fibreSection_fst, Over.comp_left, Over.comp_left, Category.assoc,
      (Over.isPullback_pullback_map_left s b).w, fibreSection_fst_assoc,
      ]
  · exact (Over.w _).trans (Over.w _).symm

variable (f : C ⟶ S)
  [HasPicardScheme f] [HasPicardComponent f 0]

/-- Add the prescribed point in degree `d` to the restriction of the given
Jacobian morphism. The codomain is the full Picard scheme of the fibre. -/
def fibreTranslate (s : U ⟶ S) {T : Over S} (i : T ⟶ picardComponent f 0)
    {d : ℤ} [HasPicardComponent f d]
    (x : 𝟙_ (Over U) ⟶ (Over.pullback s).obj (picardComponent f d)) :
    (Over.pullback s).obj T ⟶ picardScheme (pullback.fst s f) :=
  baseChangedPicardMorphism f s (i ≫ picardComponentι f 0) ≫
    (leftTranslation (x ≫ (Over.pullback s).map (picardComponentι f d) ≫
      (picardSchemeBaseChangeIso f s).inv)).hom

set_option backward.isDefEq.respectTransparency false in
theorem fibreTranslate_eq (s : U ⟶ S) {T : Over S} (i : T ⟶ picardComponent f 0)
    {d : ℤ} [HasPicardComponent f d] (a : 𝟙_ (Over S) ⟶ picardComponent f d) :
    fibreTranslate f s i (fibreSection s a) =
      baseChangedPicardMorphism f s
        ((i ≫ picardComponentι f 0) ≫ (leftTranslation (a ≫ picardComponentι f d)).hom) := by
  rw [specialize_translate, fibreSection_comp, Category.assoc]
  rfl

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "Sᵣ" => Spec (CommRingCat.of R)
local notation "s₀" => Spec.algebraMap R (IsLocalRing.ResidueField R)
local notation "sη" => Spec.algebraMap R K

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of R))
  [IsProper p] [RelativeDimensionLE 1 p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]
  [HasPicardScheme p] [IsSeparated (picardScheme p).hom] [HasPicardComponent p 0]
  [IsProper (picardComponent p 0).hom] {d : ℕ} [HasPicardComponent p (d : ℤ)]


/-- All conclusions about the special translate and its family of effective
Cartier divisors, for the supplied morphism on the specified special fibre. -/
def HasDivisorFamily {k : Type u} [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k))
    [IsProper q] [RelativeDimensionLE 1 q] [HasPicardScheme q] {B : Over (Spec (.of k))}
    (n : ℕ) (b : B ⟶ picardScheme q) : Prop :=
  ∃ D : (relativeEffectiveCartierDegreeSubfunctor q n).toFunctor.obj (op B),
    let v := D.val.val.subschemeι ≫ pullback.fst B.hom q
    IsFinite v ∧ Flat v ∧ (∀ x, v.finrank x = n) ∧
    effectiveDivisorPicardClass q D = (picardSchemeRepresentableBy q).homEquiv b ∧
    ∀ {U : Over (Spec (.of k))} (y : U ⟶ B)
      (E : (relativeEffectiveCartierDegreeSubfunctor q n).toFunctor.obj (op U)),
      E = (relativeEffectiveCartierDegreeSubfunctor q n).toFunctor.map y.op D ↔
        effectiveDivisorPicardClass q E = (picardSchemeRepresentableBy q).homEquiv (y ≫ b)

set_option backward.isDefEq.respectTransparency false in
/-- Specialize an actual generic degree-d point and the actual map from the
chosen model of A. The family is on its residue fibre over the residue field. -/
theorem marked_translate_divisor_family
    (A : AbelianScheme (Spec (.of R))) (i : A.toOver ⟶ picardComponent p 0)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ (Over.pullback sη).obj (picardComponent p (d : ℤ)))
    {H : Over (Spec (.of R))} [IsProper H.hom]
    (r : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H)
    (hd : d < geometricGonality (pullback.fst s₀ p))
    (hgen : Set.range (fibreTranslate p sη i (d := (d : ℤ)) x).left ⊆ Set.range (baseChangedAbel p sη (d := d) (H := H) r).left) :
    ∃ a : 𝟙_ (Over Sᵣ) ⟶ picardComponent p (d : ℤ), fibreSection sη a = x ∧
      let b := fibreTranslate p s₀ i (d := (d : ℤ)) (fibreSection s₀ a)
      (∃ w, w ≫ baseChangedAbel p s₀ (d := d) (H := H) r = b) ∧
      HasDivisorFamily (pullback.fst s₀ p) d b := by
  have : IsProper (picardComponent p (d : ℤ)).hom := isProper_picardDegree p (d : ℤ)
  obtain ⟨a, ha, _⟩ := existsUnique_section_of_generic_point (picardComponent p (d : ℤ)) x
  let t := (i ≫ picardComponentι p 0) ≫ (leftTranslation (a ≫ picardComponentι p (d : ℤ))).hom
  rw [← ha, fibreTranslate_eq] at hgen
  let A₀ := (Over.pullback s₀).obj A.toOver
  have : Smooth A₀.hom := inferInstanceAs (Smooth (pullback.snd A.toOver.hom s₀))
  have : IsReduced A₀.left := A₀.hom.isReduced_of_smooth
  obtain ⟨w, hw, hfin, hflat, hdeg, hclass, huniq⟩ :=
    exists_divisor_family_specializing_abel_image (K := K) (d := d) (H := H) p r t hd hgen
  refine ⟨a, ha, ?_⟩
  dsimp only
  rw [fibreTranslate_eq]
  exact ⟨⟨w, hw⟩, ⟨_, hfin, hflat, hdeg, hclass, huniq⟩⟩

end
end Lemma42

#print axioms Lemma42.fibreTranslate_eq
#print axioms Lemma42.marked_translate_divisor_family
