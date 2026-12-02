import DensityModularHenselFibreComparison
import DensityPicardActualModularHensel
import DensityPicardDegreeComponentClosed
import DensityAbelTranslateCurveIso
import DensityAbelTranslateFieldExtension

/-!
# The rational Abel translate on the Henselian generic fibre
-/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open NajmanSupersingular.YOneModel
open scoped Obj

namespace GonalityDensity

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsDiscreteValuationRing modularThreeHenselDVR := modularThreeHenselDVR_isDiscreteValuationRing

local notation "R" => modularThreeDVR
local notation "Rₕ" => modularThreeHenselDVR
local notation "Kη" => modularThreeHenselFraction
local notation "S" => Spec (CommRingCat.of R)
local notation "Sₕ" => Spec (CommRingCat.of Rₕ)
local notation "Sℚ" => Spec (CommRingCat.of ℚ)
local notation "Sη" => Spec (CommRingCat.of Kη)
local notation "b" => densityThreeHenselBase
local notation "ηₕ" => densityThreeHenselGenericBase
local notation "ηℚ" => densityThreeHenselRationalBase
local notation "f₃" n => densityModularThreeStructure n
local notation "fₕ" n => densityModularThreeHenselStructure n
local notation "fℚ" n => densityModularThreeGenericStructure n
local notation "pₕ" n => pullback.fst ηₕ (fₕ n)
local notation "pℚ" n => pullback.fst ηℚ (fℚ n)
local notation "F" => Over.pullback ηₕ
local notation "Fℚ" => Over.pullback ηℚ

set_option backward.isDefEq.respectTransparency false

private instance properRational (n : ℕ) : IsProper (fℚ n) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback densityThreeGenericBase (f₃ n)).flip
    (densityModularThreeStructure_good n).2.1

private instance smoothRational (n : ℕ) : SmoothOfRelativeDimension 1 (fℚ n) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback densityThreeGenericBase (f₃ n)).flip
    (densityModularThreeStructure_good n).1

private instance geometricallyIntegralRational (n : ℕ) : GeometricallyIntegral (fℚ n) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback densityThreeGenericBase (f₃ n)).flip
    (densityModularThreeStructure_good n).2.2

private instance properHensel (n : ℕ) : IsProper (fₕ n) :=
  (densityModularThreeHenselStructure_good n).2.1

private instance smoothHensel (n : ℕ) : SmoothOfRelativeDimension 1 (fₕ n) :=
  (densityModularThreeHenselStructure_good n).1

private instance geometricallyIntegralHensel (n : ℕ) : GeometricallyIntegral (fₕ n) :=
  (densityModularThreeHenselStructure_good n).2.2

private instance neutralRationalExtended (n : ℕ) [HasPicardComponent (fℚ n) 0] :
    HasPicardComponent (pℚ n) 0 :=
  hasPicardComponent_baseChange_degree (fℚ n) ηℚ 0

private instance neutralHenselGeneric (n : ℕ) [HasPicardComponent (fₕ n) 0] :
    HasPicardComponent (pₕ n) 0 :=
  hasPicardComponent_baseChange_degree (fₕ n) ηₕ 0

/-- The comparison of the two modular generic base changes, as curves over the Henselian
fraction field. -/
def densityModularThreeHenselGenericOverIso (n : ℕ) :
    Over.mk (pₕ n) ≅ Over.mk (pℚ n) :=
  (Over.isoMk (f := Over.mk (pₕ n)) (g := Over.mk (pullback.fst (ηₕ ≫ b) (f₃ n)))
    (pullbackRightPullbackFstIso b (f₃ n) ηₕ)
    (pullbackRightPullbackFstIso_hom_fst b (f₃ n) ηₕ)) ≪≫
  (eqToIso (congrArg (fun z ↦ Over.mk (pullback.fst z (f₃ n))) densityThreeHenselFractionBase_comp)) ≪≫
  (Over.isoMk (f := Over.mk (pℚ n)) (g := Over.mk (pullback.fst (ηℚ ≫ densityThreeGenericBase) (f₃ n)))
    (pullbackRightPullbackFstIso densityThreeGenericBase (f₃ n) ηℚ)
    (pullbackRightPullbackFstIso_hom_fst densityThreeGenericBase (f₃ n) ηℚ)).symm

private theorem neutralClopen_of_cover
    {A : Type} [CommRing A] [IsNoetherianRing A]
    {C : Scheme} [C.Over (Spec (.of A))]
    [IsProper (C ↘ Spec (.of A))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of A))]
    [GeometricallyIntegral (C ↘ Spec (.of A))]
    [HasPicardScheme (C ↘ Spec (.of A))] [HasPicardComponent (C ↘ Spec (.of A)) 0]
    (j : C ⟶ projectiveLine A) [IsFinite j] [j.IsOver (Spec (.of A))] :
    IsClosedImmersion (picardComponentι (C ↘ Spec (.of A)) 0).left ∧
      IsOpenImmersion (picardComponentι (C ↘ Spec (.of A)) 0).left := by
  let : ∀ d : ℤ, HasPicardComponent (C ↘ Spec (.of A)) d :=
    fun d ↦ hasPicardComponent_of_finite_to_projectiveLine j d
  exact ⟨isClosedImmersion_picardComponentι_of_finite_to_projectiveLine j 0,
    isOpenImmersion_picardComponentι_of_finite_to_projectiveLine j 0⟩

/-- The degree-zero Picard scheme of the Henselian modular model is an open and closed
subgroup of the full relative Picard scheme. -/
theorem densityModularThreeHensel_neutralClopen (n : ℕ)
    [HasPicardScheme (fₕ n)] [HasPicardComponent (fₕ n) 0] :
    IsClosedImmersion (picardComponentι (fₕ n) 0).left ∧
      IsOpenImmersion (picardComponentι (fₕ n) 0).left := by
  let : (densityModularThreeModel n).Over S := ⟨f₃ n⟩
  let : (densityModularThreeHenselModel n).Over Sₕ := ⟨fₕ n⟩
  obtain ⟨j, hj, hjo⟩ := densityModularThree_exists_finite_map n
  have hp : IsPullback (pullback.snd b (f₃ n)) (fₕ n) (f₃ n) b :=
    (IsPullback.of_hasPullback b (f₃ n)).flip
  obtain ⟨jₕ, hjₕ, hjₕo⟩ :=
    exists_finite_to_projectiveLine_of_affine_baseChange (A := Rₕ)
      (Y := densityModularThreeHenselModel n) hp j
  have : IsProper (densityModularThreeHenselModel n ↘ Sₕ) := properHensel n
  have : SmoothOfRelativeDimension 1 (densityModularThreeHenselModel n ↘ Sₕ) := smoothHensel n
  have : GeometricallyIntegral (densityModularThreeHenselModel n ↘ Sₕ) := geometricallyIntegralHensel n
  have : HasPicardScheme (densityModularThreeHenselModel n ↘ Sₕ) := ‹HasPicardScheme (fₕ n)›
  have : HasPicardComponent (densityModularThreeHenselModel n ↘ Sₕ) 0 := ‹HasPicardComponent (fₕ n) 0›
  exact neutralClopen_of_cover jₕ

private theorem rationalNeutralClopen (n : ℕ)
    [HasPicardScheme (fℚ n)] [HasPicardComponent (fℚ n) 0] :
    IsClosedImmersion (picardComponentι (fℚ n) 0).left ∧
      IsOpenImmersion (picardComponentι (fℚ n) 0).left := by
  have : IsFinite (densityModularThreeGenericJMap n) := densityModularThreeGenericJMap_isFinite n
  have : (densityModularThreeGenericJMap n).IsOver Sℚ := densityModularThreeGenericJMap_isOver n
  have : IsProper (densityModularThreeGeneric n ↘ Sℚ) := properRational n
  have : SmoothOfRelativeDimension 1 (densityModularThreeGeneric n ↘ Sℚ) := smoothRational n
  have : GeometricallyIntegral (densityModularThreeGeneric n ↘ Sℚ) := geometricallyIntegralRational n
  have : HasPicardScheme (densityModularThreeGeneric n ↘ Sℚ) := ‹HasPicardScheme (fℚ n)›
  have : HasPicardComponent (densityModularThreeGeneric n ↘ Sℚ) 0 := ‹HasPicardComponent (fℚ n) 0›
  exact neutralClopen_of_cover (densityModularThreeGenericJMap n)

private theorem neutralClopen_baseChange
    {T U C : Scheme} (q : C ⟶ T) (g : U ⟶ T) [IsProper q]
    [HasPicardScheme q] [HasPicardComponent q 0] [HasPicardComponent (pullback.fst g q) 0]
    (h : IsClosedImmersion (picardComponentι q 0).left ∧
      IsOpenImmersion (picardComponentι q 0).left) :
    IsClosedImmersion (picardComponentι (pullback.fst g q) 0).left ∧
      IsOpenImmersion (picardComponentι (pullback.fst g q) 0).left := by
  let e := picardDegreeComponentBaseChangeIso q g 0
  let E := picardSchemeBaseChangeIso q g
  let j := picardComponentι q 0
  let i := (Over.pullback g).map j
  have he : IsIso e.hom.left := (Over.forget U).map_isIso e.hom
  have hE : IsIso E.inv.left := (Over.forget U).map_isIso E.inv
  have hc : IsClosedImmersion i.left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left g j).flip h.1
  have ho : IsOpenImmersion i.left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left g j).flip h.2
  have heq : picardComponentι (pullback.fst g q) 0 = (e.hom ≫ i) ≫ E.inv := by
    rw [picardDegreeComponentBaseChangeIso_hom_comp_ι, Category.assoc, E.hom_inv_id, Category.comp_id]
  rw [heq]
  simp only [Over.comp_left]
  exact ⟨inferInstance, inferInstance⟩

set_option maxHeartbeats 1900000 in
/-- The rational closed Abel translate gives a positive-dimensional closed abelian
subgroup in the generic fibre of the Henselian Picard scheme, with its translated locus
in the base change of the Henselian Abel image. -/
theorem exists_densityModularThreeHenselGeneric_effectiveAbelTranslate
    (n d : ℕ) [HasPicardScheme (fℚ n)] [HasPicardComponent (fℚ n) 0]
    [HasPicardScheme (fₕ n)] [HasPicardComponent (fₕ n) 0]
    {Hℚ : Over Sℚ} {Hₕ : Over Sₕ}
    (rℚ : (relativeEffectiveCartierDegreeSubfunctor (fℚ n) d).toFunctor.RepresentableBy Hℚ)
    (rₕ : (relativeEffectiveCartierDegreeSubfunctor (fₕ n) d).toFunctor.RepresentableBy Hₕ)
    [IsClosedImmersion (effectiveDivisorAbelMorphism (fℚ n) rℚ).left]
    (A : AbelianVariety ℚ)
    (i : Grp.mk A.toOver ⟶ Grp.mk (picardComponent (fℚ n) 0))
    [IsClosedImmersion i.hom.hom.left] (hDim : 0 < A.dim)
    (y : 𝟙_ (Over Sℚ) ⟶ Hℚ)
    (hRange : Set.range ((i.hom.hom ≫ picardComponentι (fℚ n) 0) ≫
      (leftTranslation (y ≫ effectiveDivisorAbelMorphism (fℚ n) rℚ)).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism (fℚ n) rℚ).left) :
    let J := Grp.mk (picardComponent (fₕ n) 0)
    let P := Grp.mk (picardScheme (fₕ n))
    let β := effectiveDivisorAbelMorphism (fₕ n) rₕ
    ∃ (iₕ : Grp.mk (A.baseChange Kη).toOver ⟶ (F).mapGrp.obj J) (yₕ : 𝟙_ (Over Sη) ⟶ (F).obj Hₕ),
      IsClosedImmersion iₕ.hom.hom.left ∧ 0 < (A.baseChange Kη).dim ∧
      Set.range ((iₕ.hom.hom ≫ (F).map (picardComponentι (fₕ n) 0)) ≫
        (leftTranslation (yₕ ≫ (F).map β : 𝟙_ (Over Sη) ⟶ ((F).mapGrp.obj P).X)).hom).left ⊆
        Set.range ((F).map β).left := by
  let fQ := fℚ n
  let fH := fₕ n
  let q := pℚ n
  let p := pₕ n
  let X := Over.mk (pₕ n)
  let Y := Over.mk (pℚ n)
  have : IsProper X.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback ηₕ (fₕ n)).flip (properHensel n)
  have : IsProper Y.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback ηℚ (fℚ n)).flip (properRational n)
  have : SmoothOfRelativeDimension 1 X.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback ηₕ (fₕ n)).flip (smoothHensel n)
  have : SmoothOfRelativeDimension 1 Y.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback ηℚ (fℚ n)).flip (smoothRational n)
  have : GeometricallyIntegral X.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback ηₕ (fₕ n)).flip (geometricallyIntegralHensel n)
  have : GeometricallyIntegral Y.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback ηℚ (fℚ n)).flip (geometricallyIntegralRational n)
  have : GeometricallyConnected (Over.mk (pₕ n)).hom :=
    inferInstanceAs (GeometricallyConnected X.hom)
  have : GeometricallyConnected (Over.mk (pℚ n)).hom :=
    inferInstanceAs (GeometricallyConnected Y.hom)
  have : IsProper (Over.mk (pₕ n)).hom := ‹IsProper X.hom›
  have : IsProper (Over.mk (pℚ n)).hom := ‹IsProper Y.hom›
  have : SmoothOfRelativeDimension 1 (Over.mk (pₕ n)).hom := ‹SmoothOfRelativeDimension 1 X.hom›
  have : SmoothOfRelativeDimension 1 (Over.mk (pℚ n)).hom := ‹SmoothOfRelativeDimension 1 Y.hom›
  have : HasPicardScheme (Over.mk (pₕ n)).hom := inferInstanceAs (HasPicardScheme (pₕ n))
  have : HasPicardScheme (Over.mk (pℚ n)).hom := inferInstanceAs (HasPicardScheme (pℚ n))
  have : HasPicardComponent (Over.mk (pₕ n)).hom 0 := neutralHenselGeneric n
  have : HasPicardComponent (Over.mk (pℚ n)).hom 0 := neutralRationalExtended n
  let rQ := relativeDivisorBaseChangeRepresentableBy fQ ηℚ rℚ
  let rH := relativeDivisorBaseChangeRepresentableBy fH ηₕ rₕ
  have hcQ := rationalNeutralClopen n
  have hcH := densityModularThreeHensel_neutralClopen n
  have hqC := neutralClopen_baseChange fQ ηℚ hcQ
  have hpC := neutralClopen_baseChange fH ηₕ hcH
  let : IsClosedImmersion (picardComponentι (fℚ n) 0).left := hcQ.1
  let : IsClosedImmersion (picardComponentι (fₕ n) 0).left := hcH.1
  let : IsClosedImmersion (picardComponentι (pℚ n) 0).left := hqC.1
  let : IsClosedImmersion (picardComponentι (pₕ n) 0).left := hpC.1
  let : IsOpenImmersion (picardComponentι (pₕ n) 0).left := hpC.2
  let : IsClosedImmersion (picardComponentι (Over.mk (pℚ n)).hom 0).left := hqC.1
  let : IsClosedImmersion (picardComponentι (Over.mk (pₕ n)).hom 0).left := hpC.1
  let : IsOpenImmersion (picardComponentι (Over.mk (pₕ n)).hom 0).left := hpC.2
  obtain ⟨i₀, v, hi₀, hDim', _, _, hv⟩ :=
    exists_baseChanged_effectiveAbelTranslate (K := Kη) fQ rℚ A i y hRange
  let y₀ : 𝟙_ (Over Sη) ⟶ (Fℚ).obj Hℚ := Functor.LaxMonoidal.ε Fℚ ≫ (Fℚ).map y
  let v₀ := (Fℚ).map v
  let e := densityModularThreeHenselGenericOverIso n
  let D := degreeDivisorSchemeSourceIso e rH rQ
  let : ConnectedSpace (A.baseChange Kη).toOver.left := inferInstance
  obtain ⟨a, ha, _, hFactor⟩ :=
    exists_effectiveAbelTranslate_of_curveIso e rH rQ i₀ y₀ v₀ hv
  let β := effectiveDivisorAbelMorphism fH rₕ
  let β' := effectiveDivisorAbelMorphism p rH
  let J := Grp.mk (picardComponent fH 0)
  let P := Grp.mk (picardScheme fH)
  let ej := picardDegreeComponentBaseChangeIso fH ηₕ 0
  let ep := picardSchemeBaseChangeIso fH ηₕ
  let j := picardComponentι fH 0
  let j' := picardComponentι p 0
  have hej : IsMonHom (N := ((F).mapGrp.obj J).X) ej.hom :=
    isMonHom_picardDegreeComponentBaseChangeIso_hom_zero fH ηₕ
  have hep : IsMonHom (N := ((F).mapGrp.obj P).X) ep.hom :=
    isMonHom_picardSchemeBaseChangeIso_hom fH ηₕ
  let iₕ : Grp.mk (A.baseChange Kη).toOver ⟶ (F).mapGrp.obj J := a ≫ Grp.ofHom ej.hom
  let yₕ : 𝟙_ (Over Sη) ⟶ (F).obj Hₕ := y₀ ≫ D.hom
  let vₕ : (A.baseChange Kη).toOver ⟶ (F).obj Hₕ := v₀ ≫ D.hom
  have hβ : β' ≫ ep.hom = (F).map β := effectiveDivisorAbelMorphism_baseChange fH ηₕ rₕ
  have hι : ej.hom ≫ (F).map j = j' ≫ ep.hom := picardDegreeComponentBaseChangeIso_hom_comp_ι fH ηₕ 0
  have hClosed : IsClosedImmersion iₕ.hom.hom.left := by
    change IsClosedImmersion (a.hom.hom.left ≫ ej.hom.left)
    have : IsIso ej.hom.left := (Over.forget Sη).map_isIso ej.hom
    infer_instance
  have hi : (a.hom.hom ≫ j') ≫ ep.hom = iₕ.hom.hom ≫ (F).map j := by
    calc
      (a.hom.hom ≫ j') ≫ ep.hom = a.hom.hom ≫ (j' ≫ ep.hom) := Category.assoc _ _ _
      _ = a.hom.hom ≫ (ej.hom ≫ (F).map j) := congrArg (a.hom.hom ≫ ·) hι.symm
      _ = _ := (Category.assoc _ _ _).symm
  have hy : (yₕ ≫ β') ≫ ep.hom = yₕ ≫ (F).map β :=
    (Category.assoc _ _ _).trans (congrArg (yₕ ≫ ·) hβ)
  let τ := (leftTranslation (yₕ ≫ (F).map β : 𝟙_ (Over Sη) ⟶ ((F).mapGrp.obj P).X)).hom
  have hE : vₕ ≫ (F).map β = (iₕ.hom.hom ≫ (F).map j) ≫ τ := by
    calc
      vₕ ≫ (F).map β = (vₕ ≫ β') ≫ ep.hom :=
        (congrArg (vₕ ≫ ·) hβ.symm).trans (Category.assoc _ _ _).symm
      _ = ((a.hom.hom ≫ j') ≫ (leftTranslation (yₕ ≫ β')).hom) ≫ ep.hom :=
        congrArg (· ≫ ep.hom) hFactor
      _ = ((a.hom.hom ≫ j') ≫ ep.hom) ≫ τ := by
        rw [Category.assoc, leftTranslation_hom_comp ep.hom, hy, ← Category.assoc]
      _ = _ := congrArg (· ≫ τ) hi
  refine ⟨iₕ, yₕ, hClosed, by rwa [hDim'], ?_⟩
  rw [← hE]
  rintro x ⟨t, rfl⟩
  exact ⟨vₕ.left t, rfl⟩

#print axioms densityModularThreeHenselGenericOverIso
#print axioms densityModularThreeHensel_neutralClopen
#print axioms exists_densityModularThreeHenselGeneric_effectiveAbelTranslate

end
end GonalityDensity
