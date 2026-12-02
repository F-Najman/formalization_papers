import Lemma42
import Lemma42HomExtension
import DensityPicardDegreeComponentClosed

/-! # Lemma 4.2 with the Picard and divisor schemes constructed from the curve -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

set_option maxHeartbeats 1800000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [PerfectField (IsLocalRing.ResidueField R)]
  {C : Scheme.{u}} (p : C ⟶ Spec (.of R))
  [hp : IsProper p] [hs : SmoothOfRelativeDimension 1 p] [hi : GeometricallyIntegral p]

local instance degreeModel (n : ℤ) : HasPicardComponent p n :=
  (goodCurve_picard_models p).choose n

local instance fullModel : HasPicardScheme p :=
  (goodCurve_picard_models p).choose_spec.choose

theorem goodModel_picard_properties :
    IsSeparated (picardScheme p).hom ∧ (∀ n : ℤ, IsProper (picardComponent p n).hom) ∧
      Smooth (picardComponent p 0).hom ∧ GeometricallyConnected (picardComponent p 0).hom :=
  (goodCurve_picard_models p).choose_spec.choose_spec

theorem isClosedImmersion_goodModel_neutral : IsClosedImmersion (picardComponentι p 0).left := by
  let : C.Over (Spec (.of R)) := ⟨p⟩
  have : IsProper (C ↘ Spec (.of R)) := hp
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of R)) := hs
  have : GeometricallyIntegral (C ↘ Spec (.of R)) := hi
  let : ∀ n : ℤ, HasPicardComponent (C ↘ Spec (.of R)) n := degreeModel p
  let : HasPicardScheme (C ↘ Spec (.of R)) := fullModel p
  obtain ⟨j, hj, hj'⟩ := Theorem11.exists_finite_pencil_goodModel (R := R) (X := C)
  exact isClosedImmersion_picardComponentι_of_finite_to_projectiveLine j 0

attribute [local instance] isClosedImmersion_goodModel_neutral hasPicardComponent_baseChange_degree

/-- An effective-divisor scheme constructed from the good model, with the
representability theorem used by its Abel map. -/
def goodDivisorScheme (d : ℕ) : Over (Spec (.of R)) := (exists_divisor_representative_goodModel p d).choose

def goodDivisorRepresentative (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy (goodDivisorScheme p d) :=
  (exists_divisor_representative_goodModel p d).choose_spec.2.some

variable {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

local notation "sη" => Spec.algebraMap R K
local notation "s₀" => Spec.algebraMap R (IsLocalRing.ResidueField R)

set_option backward.isDefEq.respectTransparency false in
/-- Over a Henselian DVR, only the good curve model, the marked abelian
model and homomorphism, and the two mathematical hypotheses on the translate
and gonality are needed. All Picard and effective-divisor models are constructed. -/
theorem lemma42_on_good_curve
    (A : AbelianScheme (Spec (.of R))) (i : Grp.mk A.toOver ⟶ Grp.mk (picardComponent p 0))
    [IsClosedImmersion ((Over.pullback sη).map i.hom.hom).left]
    (d : ℕ) (x : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (pullback.fst sη p) (d : ℤ))
    (hd : d < geometricGonality (pullback.fst s₀ p))
    (hgen : Set.range (translatedReduction p sη i (d := (d : ℤ)) x).left ⊆
      Set.range (baseChangedAbel p sη (d := d) (H := goodDivisorScheme p d) (goodDivisorRepresentative p d)).left) :
    IsFinite (kernel (jacobianFibreHom p s₀ i)).X.hom ∧
    ∃ a : 𝟙_ (Over (Spec (.of R))) ⟶ picardComponent p (d : ℤ),
      fibreSection sη a ≫ (picardDegreeComponentBaseChangeIso p sη (d : ℤ)).inv = x ∧
      let x₀ := fibreSection s₀ a ≫ (picardDegreeComponentBaseChangeIso p s₀ (d : ℤ)).inv
      let b := translatedReduction p s₀ i (d := (d : ℤ)) x₀
      (∃ w, w ≫ baseChangedAbel p s₀ (d := d) (H := goodDivisorScheme p d)
        (goodDivisorRepresentative p d) = b) ∧ HasDivisorFamily (pullback.fst s₀ p) d b := by
  have : IsSeparated (picardScheme p).hom := (goodModel_picard_properties p).1
  have : IsProper (picardComponent p 0).hom := (goodModel_picard_properties p).2.1 0
  have : Smooth (picardComponent p 0).hom := (goodModel_picard_properties p).2.2.1
  have : IsProper (goodDivisorScheme p d).hom := (exists_divisor_representative_goodModel p d).choose_spec.1
  exact lemma42_of_abelian_model p A i x (goodDivisorRepresentative p d) hd hgen

/-- A good reduction of the specified inclusion. Its marking records the original
generic homomorphism in the native Jacobian, before forming any special fibre. -/
structure ModelOfInclusion (Aη : AbelianVariety K)
    (j : Grp.mk Aη.toOver ⟶ Grp.mk (picardComponent (pullback.fst sη p) 0)) where
  model : AbelianScheme (Spec (.of R))
  inclusion : Grp.mk model.toOver ⟶ Grp.mk (picardComponent p 0)
  marking : Grp.mk Aη.toOver ≅ (Over.pullback sη).mapGrp.obj (Grp.mk model.toOver)
  agrees : marking.hom ≫ jacobianFibreHom p sη inclusion = j

set_option backward.isDefEq.respectTransparency false in
/-- A good model of A, marked on its generic fibre, automatically extends the
prescribed inclusion. No extension of the homomorphism is an input. -/
def modelOfInclusionOfGoodReduction (Aη : AbelianVariety K)
    (j : Grp.mk Aη.toOver ⟶ Grp.mk (picardComponent (pullback.fst sη p) 0))
    (B : AbelianScheme (Spec (.of R)))
    (m : Grp.mk Aη.toOver ≅ (Over.pullback sη).mapGrp.obj (Grp.mk B.toOver)) :
    ModelOfInclusion p Aη j := by
  let J : AbelianScheme (Spec (.of R)) := ⟨picardComponent p 0, inferInstance,
    (goodModel_picard_properties p).2.1 0, (goodModel_picard_properties p).2.2.1, (goodModel_picard_properties p).2.2.2⟩
  let e := jacobianFibreIso p sη
  let u := m.inv ≫ j ≫ e.hom
  let ext := existsUnique_extend_abelianScheme_hom (R := R) (K := K) B J u
  let v := ext.exists.choose
  have hv : (Over.pullback sη).mapGrp.map v = u := ext.exists.choose_spec
  refine ⟨B, v, m, ?_⟩
  change m.hom ≫ (Over.pullback sη).mapGrp.map v ≫ e.inv = j
  rw [hv]
  simp [u]

set_option backward.isDefEq.respectTransparency false in
/-- In this version the hypotheses on W_d and the closed immersion are stated
on the original abelian variety and original inclusion. The supplied model
provides the meaning of “the reduction of the inclusion”. -/
theorem lemma42_of_marked_reduction
    (Aη : AbelianVariety K)
    (j : Grp.mk Aη.toOver ⟶ Grp.mk (picardComponent (pullback.fst sη p) 0))
    [IsClosedImmersion j.hom.hom.left] (M : ModelOfInclusion p Aη j)
    (d : ℕ) (x : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (pullback.fst sη p) (d : ℤ))
    (hd : d < geometricGonality (pullback.fst s₀ p))
    (hgen : Set.range ((j.hom.hom ≫ picardComponentι (pullback.fst sη p) 0) ≫
      (leftTranslation (x ≫ picardComponentι (pullback.fst sη p) (d : ℤ))).hom).left ⊆
      Set.range (baseChangedAbel p sη (d := d) (H := goodDivisorScheme p d) (goodDivisorRepresentative p d)).left) :
    IsFinite (kernel (jacobianFibreHom p s₀ M.inclusion)).X.hom ∧
    ∃ a : 𝟙_ (Over (Spec (.of R))) ⟶ picardComponent p (d : ℤ),
      fibreSection sη a ≫ (picardDegreeComponentBaseChangeIso p sη (d : ℤ)).inv = x ∧
      let x₀ := fibreSection s₀ a ≫ (picardDegreeComponentBaseChangeIso p s₀ (d : ℤ)).inv
      let b := translatedReduction p s₀ M.inclusion (d := (d : ℤ)) x₀
      (∃ w, w ≫ baseChangedAbel p s₀ (d := d) (H := goodDivisorScheme p d)
        (goodDivisorRepresentative p d) = b) ∧ HasDivisorFamily (pullback.fst s₀ p) d b := by
  rcases M with ⟨B, i, m, hmark⟩
  dsimp only
  let e := jacobianFibreIso p sη
  have he : (Over.pullback sη).mapGrp.map i = m.inv ≫ j ≫ e.hom := by
    rw [← hmark]
    simp [jacobianFibreHom, e]
  have hIso {G H : Grp (Over (Spec (.of K)))} (t : G ≅ H) : IsIso t.hom.hom.hom.left :=
    (Grp.forget _ ⋙ Over.forget _).map_isIso t.hom
  have : IsIso m.inv.hom.hom.left := hIso m.symm
  have : IsIso m.hom.hom.hom.left := hIso m
  have : IsIso e.hom.hom.hom.left := hIso e
  have hclosed : IsClosedImmersion ((Over.pullback sη).map i.hom.hom).left := by
    change IsClosedImmersion ((Over.pullback sη).mapGrp.map i).hom.hom.left
    rw [he]
    change IsClosedImmersion (m.inv.hom.hom.left ≫ j.hom.hom.left ≫ e.hom.hom.hom.left)
    infer_instance
  apply lemma42_on_good_curve p B i d x hd
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, rfl⟩ := m.hom.hom.hom.left.homeomorph.surjective y
  apply hgen
  refine ⟨z, ?_⟩
  have hmaps : (j.hom.hom ≫ picardComponentι (pullback.fst sη p) 0) ≫
      (leftTranslation (x ≫ picardComponentι (pullback.fst sη p) (d : ℤ))).hom =
      m.hom.hom.hom ≫ translatedReduction p sη i (d := (d : ℤ)) x := by
    rw [← hmark]
    change ((m.hom.hom.hom ≫ (jacobianFibreHom p sη i).hom.hom) ≫ _) ≫ _ = _
    simp only [translatedReduction, Category.assoc]
  exact congrArg (fun m ↦ m.left z) hmaps

end
end Lemma42

#print axioms Lemma42.lemma42_on_good_curve

#print axioms Lemma42.modelOfInclusionOfGoodReduction
#print axioms Lemma42.lemma42_of_marked_reduction
