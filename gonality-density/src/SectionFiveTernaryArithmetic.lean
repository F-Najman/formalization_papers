import SectionFiveTernaryArithmeticTranslate
import DensityModularHenselSpecialization
import DensityPicardHenselianDescent
import DensityPicardClosedAbelToNeutral
import DensityPicardPerfectFieldDescent
import DensityDegreeDivisorProjective
import DensityGeometricHorizontalFamily
import DensitySliceProjective
import DensityMordellLangArithmeticPointedHeight
import DensityMordellLangEffectiveTranslate
import ModularCanonicalThreeAbel
import SporadicLifts

/-! # Arithmetic specialization of degree-divisor families at 3 -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization
open NajmanSupersingular.YOneModel
open Scheme

namespace SectionFive

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local notation "R" => modularThreeDVR
local notation "Rₕ" => modularThreeHenselDVR
local notation "S" => Spec (CommRingCat.of R)
local notation "Sₕ" => Spec (CommRingCat.of Rₕ)
local notation "Sℚ" => Spec (CommRingCat.of ℚ)
local notation "S₉" => baseField TernaryNine
local notation "b" => densityThreeHenselBase
local notation "rbase" => densityThreeGenericBase
local notation "s₉" => densityThreeNineBase

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A projective abelian parameter of positive dimension on the actual divisor functor
of a curve over F₉, with infinitely many distinct geometric fibres. -/
def HasVaryingTernaryDivisorFamily {X : Scheme} (p : X ⟶ S₉) [IsProper p]
    [RelativeDimensionLE 1 p] (d : ℕ) : Prop :=
  letI : X.Over S₉ := ⟨p⟩
  ∃ (A : AbelianVariety TernaryNine) (m : ℕ) (_ : SmoothOfRelativeDimension (m + 1) A.toOver.hom)
      (D : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.obj (op (Over.mk A.toOver.hom))),
    (Set.range (geometricCartierFibre A.toOver.hom D.val.val)).Infinite ∧
    ∃ (σ : Type) (_ : Finite σ)
      (j : A.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ TernaryNine)),
      IsClosedImmersion j ∧
      j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ TernaryNine) = A.toOver.hom

set_option maxHeartbeats 1100000 in
private theorem hasVaryingTernaryDivisorFamily_of_mono {X : Scheme} (p : X ⟶ S₉)
    [IsProper p] [RelativeDimensionLE 1 p] (d : ℕ)
    (A : AbelianVariety TernaryNine) (hDim : 0 < A.dim)
    (hProj : letI : A.toScheme.Over S₉ := ⟨A.toOver.hom⟩
      A.toScheme.IsProjectiveOver TernaryNine)
    {H : Over S₉} (r : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H)
    (w : Over.mk A.toOver.hom ⟶ H) [Mono w.left] :
    HasVaryingTernaryDivisorFamily p d := by
  let D := r.homEquiv w
  obtain ⟨m, hSmooth⟩ := exists_smoothOfRelativeDimension_succ_of_abelian_dim_pos A hDim
  have hdim : topologicalKrullDim A.toScheme = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension A.toOver.hom
  have : Nontrivial A.toScheme := not_subsingleton_iff_nontrivial.mp fun hSub ↦ by
    have hZero : topologicalKrullDim A.toScheme = 0 :=
      topologicalKrullDim_eq_zero_iff_subsingleton.mpr hSub
    rw [hdim] at hZero
    have hpos : (0 : WithBot ℕ∞) < ((m + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast Nat.succ_pos m
    exact hpos.ne' hZero
  let : X.Over S₉ := ⟨p⟩
  have hMono : Mono w := Over.mono_of_mono_left w
  have hInj : Function.Injective (geometricCartierFibre (C := X) A.toOver.hom D.val.val) := by
    intro y z hz
    have heq : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.map y.op D =
        (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.map z.op D :=
      Subtype.ext (Subtype.ext hz)
    apply (cancel_mono w).mp
    apply r.homEquiv.injective
    rw [r.homEquiv_comp, r.homEquiv_comp]
    exact heq
  have hInf := infinite_geometric_parameter_points A.toOver.hom
  let : A.toScheme.Over S₉ := ⟨A.toOver.hom⟩
  have : A.toScheme.IsProjectiveOver TernaryNine := hProj
  obtain ⟨σ, hσ, j, hj⟩ :=
    exists_polynomialProjectiveEmbedding («R» := TernaryNine) (X := A.toScheme)
  exact ⟨A, m, hSmooth, D, Set.infinite_range_of_injective hInj, σ, hσ, j.left, hj, Over.w j⟩

variable {X : Scheme} (p : X ⟶ S)
  [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]

omit [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p] in
private theorem finiteMap_baseChange {A : Type} [CommRing A] (g : Spec (.of A) ⟶ S)
    (j : X ⟶ projectiveLine R) [IsFinite j]
    (hj : j ≫ (projectiveLine R ↘ S) = p) :
    letI : (pullback g p).Over (Spec (.of A)) := ⟨pullback.fst g p⟩
    ∃ j' : pullback g p ⟶ projectiveLine A, IsFinite j' ∧ j'.IsOver (Spec (.of A)) := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective g
  let : Algebra R A := a.hom.toAlgebra
  let : X.Over S := ⟨p⟩
  let : j.IsOver S := ⟨hj⟩
  let : (pullback (Spec.map a) p).Over (Spec (.of A)) := ⟨pullback.fst (Spec.map a) p⟩
  exact exists_finite_to_projectiveLine_of_affine_baseChange (A := A)
    (IsPullback.of_hasPullback (Spec.map a) p).flip j

private theorem properDivisorScheme (j : X ⟶ projectiveLine R) [IsFinite j]
    (hj : j ≫ (projectiveLine R ↘ S) = p) (d : ℕ) :
    ∃ H : Over S, IsProper H.hom ∧
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H) := by
  subst p
  exact ⟨finiteToProjectiveDegreeDivisorScheme R j d, inferInstance,
    ⟨finiteToProjectiveDegreeDivisorSchemeRepresentableBy R j d⟩⟩

private theorem geometricGonality_baseChange (d : ℕ)
    (hd : ∀ {K : Type} [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      d < fieldMorphismGonality (pullback.fst g p))
    {T : Scheme} (t : T ⟶ S) {K : Type} [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T) :
    d < fieldMorphismGonality (pullback.fst g (pullback.fst t p)) := by
  rw [fieldMorphismGonality_eq_of_isoOver (pullbackRightPullbackFstIso t p g)
    (pullbackRightPullbackFstIso_hom_fst t p g)]
  exact hd (g ≫ t)

local notation "q" => pullback.fst rbase p
local notation "fₕ" => pullback.fst b p
local notation "f₉" => pullback.fst s₉ p

set_option maxHeartbeats 2200000 in
private theorem exists_ternaryRational_effectiveAbelTranslate
    (j : X ⟶ projectiveLine R) [IsFinite j] (hj : j ≫ (projectiveLine R ↘ S) = p)
    (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S)
    (d : ℕ) (hd : ∀ {K : Type} [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      d < fieldMorphismGonality (pullback.fst g p))
    (hInf : (SporadicLifts.pointsOfDegree q d).Infinite)
    {H : Over S} [IsProper H.hom]
    (r : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.RepresentableBy H) :
    ∃ (hP : HasPicardScheme q) (h₀ : HasPicardComponent q 0),
      letI := hP
      letI := h₀
      let β := effectiveDivisorAbelMorphism q (relativeDivisorBaseChangeRepresentableBy p rbase r)
      (IsClosedImmersion (picardComponentι q 0).left ∧
        IsOpenImmersion (picardComponentι q 0).left) ∧ IsClosedImmersion β.left ∧
      ∃ (A : AbelianVariety ℚ) (i : Grp.mk A.toOver ⟶ Grp.mk (picardComponent q 0))
        (y : 𝟙_ (Over Sℚ) ⟶ (Over.pullback rbase).obj H),
        IsClosedImmersion i.hom.hom.left ∧ 0 < A.dim ∧
        Set.range ((i.hom.hom ≫ picardComponentι q 0) ≫ (leftTranslation (y ≫ β)).hom).left ⊆
          Set.range β.left := by
  let Xℚ := pullback rbase p
  let : Xℚ.Over Sℚ := ⟨q⟩
  have : IsProper (Xℚ ↘ Sℚ) := inferInstanceAs (IsProper q)
  have : SmoothOfRelativeDimension 1 (Xℚ ↘ Sℚ) := inferInstanceAs (SmoothOfRelativeDimension 1 q)
  have : GeometricallyIntegral (Xℚ ↘ Sℚ) := inferInstanceAs (GeometricallyIntegral q)
  have : IsIntegral Xℚ := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : Xℚ.IsCurveOver ℚ := ⟨topologicalKrullDim_eq_of_smoothOfRelativeDimension q⟩
  obtain ⟨jℚ, hfinℚ, hjℚ⟩ := finiteMap_baseChange p rbase j hj
  obtain ⟨J, ⟨rJ⟩⟩ := exists_picardComponentZeroAbelianScheme_over_perfectField jℚ
  let h₀ : HasPicardComponent q 0 := rJ.isRepresentable
  let : HasPicardComponent (Xℚ ↘ Sℚ) 0 := h₀
  let e := (picardComponentRepresentableBy q 0).uniqueUpToIso rJ
  have hE : IsIso e.hom.left := (Over.forget Sℚ).map_isIso e.hom
  have : GeometricallyIntegral J.toOver.hom := Smooth.geometricallyIntegral _
  have : IsProper (picardComponent (Xℚ ↘ Sℚ) 0).hom := by
    change IsProper (picardComponent q 0).hom
    rw [← Over.w e.hom]
    infer_instance
  have : GeometricallyIntegral (picardComponent (Xℚ ↘ Sℚ) 0).hom := by
    change GeometricallyIntegral (picardComponent q 0).hom
    rw [← Over.w e.hom]
    infer_instance
  let t := (pullback.lift (𝟙 Sℚ) (rbase ≫ σ) (by simp [hσ]) : Sℚ ⟶ Xℚ)
  have ht : t ≫ q = 𝟙 Sℚ := pullback.lift_fst _ _ _
  let : ∀ m : ℤ, HasPicardComponent (Xℚ ↘ Sℚ) m := fun m ↦ hasPicardComponent_of_section q t ht m
  let hP : HasPicardScheme q := hasPicardScheme_of_represented_degree_components jℚ
  let : HasPicardScheme (Xℚ ↘ Sℚ) := hP
  have : IsSeparated (picardScheme q).hom :=
    TauCeti.AlgebraicGeometry.isSeparated_of_grpObj (picardScheme q)
  have hClose : IsClosedImmersion (picardComponentι q 0).left :=
    isClosedImmersion_picardComponentι_of_finite_to_projectiveLine jℚ 0
  have hOpen : IsOpenImmersion (picardComponentι q 0).left :=
    isOpenImmersion_picardComponentι_of_finite_to_projectiveLine jℚ 0
  let Hℚ := (Over.pullback rbase).obj H
  have : IsProper Hℚ.hom := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback H.hom rbase) inferInstance
  let rℚ := relativeDivisorBaseChangeRepresentableBy p rbase r
  have hβ : IsClosedImmersion (effectiveDivisorAbelMorphism q rℚ).left :=
    isClosedImmersion_effectiveDivisorAbelMorphism_of_geometricFieldGonality q rℚ
      (fun g ↦ geometricGonality_baseChange p d hd rbase g)
  have : IsClosedImmersion (effectiveDivisorAbelMorphism (Xℚ ↘ Sℚ) rℚ).left := hβ
  let eℚ := Spec.algebraMap ℚ (AlgebraicClosure ℚ)
  have hBelow : d < gonality ℚ Xℚ.functionField :=
    (geometricGonality_baseChange p d hd rbase eℚ).trans_le
      (fieldMorphismGonality_le_of_isPullback (IsPullback.of_hasPullback eℚ q).flip)
  have hInfinite : Infinite (ClosedPointsOfDegree (k := ℚ) (X := Xℚ) d) :=
    Set.infinite_coe_iff.mpr hInf
  obtain ⟨A, i, y, hi, hDim, _, hImage⟩ :=
    exists_effective_rational_abelian_translate (C := Xℚ)
      (numberField_mordellLangRationalCosetCover _) hBelow hInfinite rℚ
  exact ⟨hP, h₀, ⟨hClose, hOpen⟩, hβ, A, i, y, hi, hDim, hImage⟩

set_option maxHeartbeats 3000000 in
/-- If infinitely many degree-`d` closed points lie on the rational fibre of a pointed
smooth proper curve over the three-local DVR, its F₉ divisor scheme admits a varying
projective abelian family whenever all geometric fibres have gonality greater than `d`. -/
theorem hasVaryingTernaryDivisorFamily_of_infinite
    (j : X ⟶ projectiveLine R) [IsFinite j] (hj : j ≫ (projectiveLine R ↘ S) = p)
    (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S)
    (d : ℕ) (hd : ∀ {K : Type} [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      d < fieldMorphismGonality (pullback.fst g p))
    (hInf : (SporadicLifts.pointsOfDegree q d).Infinite) :
    HasVaryingTernaryDivisorFamily f₉ d := by
  obtain ⟨H, hH, ⟨r⟩⟩ := properDivisorScheme p j hj d
  obtain ⟨hPℚ, h₀ℚ, hcℚ, hβℚ, A, i, y, hi, hDim, hGen⟩ :=
    exists_ternaryRational_effectiveAbelTranslate p j hj σ hσ d hd hInf r
  let : HasPicardScheme q := hPℚ
  let : HasPicardComponent q 0 := h₀ℚ
  let rℚ := relativeDivisorBaseChangeRepresentableBy p rbase r
  have : IsClosedImmersion (effectiveDivisorAbelMorphism q rℚ).left := hβℚ
  let Xₕ := pullback b p
  let : Xₕ.Over Sₕ := ⟨fₕ⟩
  have : IsProper (Xₕ ↘ Sₕ) := inferInstanceAs (IsProper fₕ)
  have : SmoothOfRelativeDimension 1 (Xₕ ↘ Sₕ) := inferInstanceAs (SmoothOfRelativeDimension 1 fₕ)
  have : GeometricallyIntegral (Xₕ ↘ Sₕ) := inferInstanceAs (GeometricallyIntegral fₕ)
  have : HenselianLocalRing Rₕ := Henselization.henselianLocalRing (IsLocalRing.maximalIdeal R)
  have : IsNoetherianRing Rₕ := Henselization.isNoetherianRing (IsLocalRing.maximalIdeal R)
  have : PerfectField (IsLocalRing.ResidueField Rₕ) :=
    PerfectField.of_ringEquiv modularThreeHenselResidueFieldIso.symm
  obtain ⟨jₕ, hfinₕ, hjₕ⟩ := finiteMap_baseChange p b j hj
  obtain ⟨J, ⟨rJ⟩⟩ := exists_picardComponentZeroAbelianScheme_over_henselian_perfectResidue jₕ
  let : HasPicardComponent fₕ 0 := rJ.isRepresentable
  let : HasPicardComponent (Xₕ ↘ Sₕ) 0 := inferInstanceAs (HasPicardComponent fₕ 0)
  let e := (picardComponentRepresentableBy fₕ 0).uniqueUpToIso rJ
  have : IsIso e.hom.left := (Over.forget Sₕ).map_isIso e.hom
  have hPrₕ : IsProper (picardComponent (Xₕ ↘ Sₕ) 0).hom := by
    change IsProper (picardComponent fₕ 0).hom
    rw [← Over.w e.hom]
    infer_instance
  let t := (pullback.lift (𝟙 Sₕ) (b ≫ σ) (by simp [hσ]) : Sₕ ⟶ Xₕ)
  have ht : t ≫ fₕ = 𝟙 Sₕ := pullback.lift_fst _ _ _
  let : ∀ m : ℤ, HasPicardComponent (Xₕ ↘ Sₕ) m :=
    fun m ↦ hasPicardComponent_of_section fₕ t ht m
  let hPₕ : HasPicardScheme fₕ := hasPicardScheme_of_represented_degree_components jₕ
  let : HasPicardScheme (Xₕ ↘ Sₕ) := hPₕ
  let : HasPicardScheme fₕ := hPₕ
  have hcₕ : IsClosedImmersion (picardComponentι fₕ 0).left ∧
      IsOpenImmersion (picardComponentι fₕ 0).left :=
    ⟨isClosedImmersion_picardComponentι_of_finite_to_projectiveLine jₕ 0,
      isOpenImmersion_picardComponentι_of_finite_to_projectiveLine jₕ 0⟩
  have : IsSeparated (picardScheme fₕ).hom := isSeparated_picardScheme_of_proper_neutral jₕ
  let Hₕ := (Over.pullback b).obj H
  have : IsProper Hₕ.hom := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback H.hom b) hH
  let rₕ := relativeDivisorBaseChangeRepresentableBy p b r
  let β := effectiveDivisorAbelMorphism fₕ rₕ
  have hβ : IsClosedImmersion β.left :=
    isClosedImmersion_effectiveDivisorAbelMorphism_of_geometricFieldGonality fₕ rₕ
      (fun g ↦ geometricGonality_baseChange p d hd b g)
  obtain ⟨iₕ, yₕ, hiₕ, hDimₕ, hGenₕ⟩ :=
    exists_ternaryHenselGeneric_effectiveAbelTranslate p d hcℚ hcₕ rℚ rₕ A i hDim y hGen
  let G := Grp.mk (picardComponent fₕ 0)
  let P := Grp.mk (picardScheme fₕ)
  let u := picardComponentι fₕ 0
  have : IsProper G.X.hom := hPrₕ
  have : IsClosedImmersion u.left := hcₕ.1
  obtain ⟨B, w, hB, hw⟩ := exists_threeNine_divisorParameter_of_henselTranslate
    G P u (A.baseChange modularThreeHenselFraction) iₕ hDimₕ β yₕ hGenₕ
  let H₉ := (Over.pullback s₉).obj H
  have : IsProper H₉.hom := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback H.hom s₉) hH
  let r₉ := relativeDivisorBaseChangeRepresentableBy p s₉ r
  let X₉ := pullback s₉ p
  let : X₉.Over S₉ := ⟨f₉⟩
  have : IsProper (X₉ ↘ S₉) := inferInstanceAs (IsProper f₉)
  have : SmoothOfRelativeDimension 1 (X₉ ↘ S₉) := inferInstanceAs (SmoothOfRelativeDimension 1 f₉)
  have : GeometricallyIntegral (X₉ ↘ S₉) := inferInstanceAs (GeometricallyIntegral f₉)
  obtain ⟨j₉, hfin₉, hj₉⟩ := finiteMap_baseChange p s₉ j hj
  let : H₉.left.Over S₉ := ⟨H₉.hom⟩
  let : B.toScheme.Over S₉ := ⟨B.toOver.hom⟩
  have : H₉.left.IsProjectiveOver TernaryNine :=
    isProjectiveOver_degreeDivisor_of_finite_to_projectiveLine j₉ r₉
  have : w.left.IsOver S₉ := ⟨Over.w w⟩
  have hProj : B.toScheme.IsProjectiveOver TernaryNine :=
    Scheme.IsProjectiveOver.of_isClosedImmersion TernaryNine w.left
  exact hasVaryingTernaryDivisorFamily_of_mono f₉ d B hB hProj r₉ w

#print axioms hasVaryingTernaryDivisorFamily_of_infinite

end
end SectionFive
