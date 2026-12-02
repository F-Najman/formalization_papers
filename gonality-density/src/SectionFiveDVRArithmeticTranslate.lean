import DensityPicardDegreeComponentClosed
import DensityAbelTranslateCurveIso
import DensityAbelTranslateFieldExtension

/-! # Transporting a rational Abel translate to the Henselian generic fibre -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity
open scoped Obj

namespace SectionFive

noncomputable section

variable {S Sₕ C : Scheme} {K : Type} [Field K] [Algebra ℚ K]
    (b : Sₕ ⟶ S) (baseQ : Spec (CommRingCat.of ℚ) ⟶ S)
    (baseK : Spec (CommRingCat.of K) ⟶ Sₕ)
    (f₃ : C ⟶ S)

local notation "Sℚ" => Spec (CommRingCat.of ℚ)
local notation "Sη" => Spec (CommRingCat.of K)
local notation "baseKQ" => Spec.algebraMap ℚ K
local notation "F" => Over.pullback baseK
local notation "Fℚ" => Over.pullback baseKQ

set_option backward.isDefEq.respectTransparency false

local notation "fₕ" => pullback.fst b f₃
local notation "fℚ" => pullback.fst baseQ f₃
local notation "pₕ" => pullback.fst baseK fₕ
local notation "pℚ" => pullback.fst baseKQ fℚ

/-- The comparison of the two generic base changes, as curves over the Henselian
fraction field. -/
def dvrHenselGenericOverIso (hBase : baseK ≫ b = baseKQ ≫ baseQ) :
    Over.mk (pₕ) ≅ Over.mk (pℚ) :=
  (Over.isoMk (f := Over.mk (pₕ)) (g := Over.mk (pullback.fst (baseK ≫ b) (f₃)))
    (pullbackRightPullbackFstIso b (f₃) baseK)
    (pullbackRightPullbackFstIso_hom_fst b (f₃) baseK)) ≪≫
  (eqToIso (congrArg (fun z ↦ Over.mk (pullback.fst z (f₃))) hBase)) ≪≫
  (Over.isoMk (f := Over.mk (pℚ)) (g := Over.mk (pullback.fst (baseKQ ≫ baseQ) (f₃)))
    (pullbackRightPullbackFstIso baseQ (f₃) baseKQ)
    (pullbackRightPullbackFstIso_hom_fst baseQ (f₃) baseKQ)).symm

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


variable [IsProper f₃] [SmoothOfRelativeDimension 1 f₃] [GeometricallyIntegral f₃]

private instance properRational : IsProper fℚ := inferInstance
private instance smoothRational : SmoothOfRelativeDimension 1 fℚ := inferInstance
private instance geometricallyIntegralRational : GeometricallyIntegral fℚ := inferInstance

private instance properHensel : IsProper fₕ := inferInstance
private instance smoothHensel : SmoothOfRelativeDimension 1 fₕ := inferInstance
private instance geometricallyIntegralHensel : GeometricallyIntegral fₕ := inferInstance

private instance neutralRationalExtended [HasPicardComponent (fℚ) 0] :
    HasPicardComponent pℚ 0 :=
  hasPicardComponent_baseChange_degree fℚ baseKQ 0

private instance neutralHenselGeneric [HasPicardComponent (fₕ) 0] :
    HasPicardComponent pₕ 0 :=
  hasPicardComponent_baseChange_degree fₕ baseK 0

set_option maxHeartbeats 1900000 in
/-- The rational closed Abel translate gives a positive-dimensional closed abelian
subgroup in the generic fibre of the Henselian Picard scheme, with its translated locus
in the base change of the Henselian Abel image. -/
theorem exists_dvrHenselGeneric_effectiveAbelTranslate
    (hBase : baseK ≫ b = baseKQ ≫ baseQ)
    (d : ℕ) [HasPicardScheme (fℚ)] [HasPicardComponent (fℚ) 0]
    [HasPicardScheme (fₕ)] [HasPicardComponent (fₕ) 0]
    (hcQ : IsClosedImmersion (picardComponentι (fℚ) 0).left ∧
      IsOpenImmersion (picardComponentι (fℚ) 0).left)
    (hcH : IsClosedImmersion (picardComponentι (fₕ) 0).left ∧
      IsOpenImmersion (picardComponentι (fₕ) 0).left)
    {Hℚ : Over Sℚ} {Hₕ : Over Sₕ}
    (rℚ : (relativeEffectiveCartierDegreeSubfunctor (fℚ) d).toFunctor.RepresentableBy Hℚ)
    (rₕ : (relativeEffectiveCartierDegreeSubfunctor (fₕ) d).toFunctor.RepresentableBy Hₕ)
    [IsClosedImmersion (effectiveDivisorAbelMorphism (fℚ) rℚ).left]
    (A : AbelianVariety ℚ)
    (i : Grp.mk A.toOver ⟶ Grp.mk (picardComponent (fℚ) 0))
    [IsClosedImmersion i.hom.hom.left] (hDim : 0 < A.dim)
    (y : 𝟙_ (Over Sℚ) ⟶ Hℚ)
    (hRange : Set.range ((i.hom.hom ≫ picardComponentι (fℚ) 0) ≫
      (leftTranslation (y ≫ effectiveDivisorAbelMorphism (fℚ) rℚ)).hom).left ⊆
      Set.range (effectiveDivisorAbelMorphism (fℚ) rℚ).left) :
    let J := Grp.mk (picardComponent (fₕ) 0)
    let P := Grp.mk (picardScheme (fₕ))
    let β := effectiveDivisorAbelMorphism (fₕ) rₕ
    ∃ (iₕ : Grp.mk (A.baseChange K).toOver ⟶ (F).mapGrp.obj J) (yₕ : 𝟙_ (Over Sη) ⟶ (F).obj Hₕ),
      IsClosedImmersion iₕ.hom.hom.left ∧ 0 < (A.baseChange K).dim ∧
      Set.range ((iₕ.hom.hom ≫ (F).map (picardComponentι (fₕ) 0)) ≫
        (leftTranslation (yₕ ≫ (F).map β : 𝟙_ (Over Sη) ⟶ ((F).mapGrp.obj P).X)).hom).left ⊆
        Set.range ((F).map β).left := by
  let fQ := fℚ
  let fH := fₕ
  let p := pₕ
  let X := Over.mk (pₕ)
  let Y := Over.mk (pℚ)
  have : IsProper X.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback baseK (fₕ)).flip (properHensel b f₃)
  have : IsProper Y.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback baseKQ (fℚ)).flip (properRational baseQ f₃)
  have : SmoothOfRelativeDimension 1 X.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback baseK (fₕ)).flip (smoothHensel b f₃)
  have : SmoothOfRelativeDimension 1 Y.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback baseKQ (fℚ)).flip (smoothRational baseQ f₃)
  have : GeometricallyIntegral X.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback baseK (fₕ)).flip (geometricallyIntegralHensel b f₃)
  have : GeometricallyIntegral Y.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback baseKQ (fℚ)).flip (geometricallyIntegralRational baseQ f₃)
  have : GeometricallyConnected (Over.mk (pₕ)).hom :=
    inferInstanceAs (GeometricallyConnected X.hom)
  have : GeometricallyConnected (Over.mk (pℚ)).hom :=
    inferInstanceAs (GeometricallyConnected Y.hom)
  have : IsProper (Over.mk (pₕ)).hom := ‹IsProper X.hom›
  have : IsProper (Over.mk (pℚ)).hom := ‹IsProper Y.hom›
  have : SmoothOfRelativeDimension 1 (Over.mk (pₕ)).hom := ‹SmoothOfRelativeDimension 1 X.hom›
  have : SmoothOfRelativeDimension 1 (Over.mk (pℚ)).hom := ‹SmoothOfRelativeDimension 1 Y.hom›
  have : HasPicardScheme (Over.mk (pₕ)).hom := inferInstanceAs (HasPicardScheme (pₕ))
  have : HasPicardScheme (Over.mk (pℚ)).hom := inferInstanceAs (HasPicardScheme (pℚ))
  have : HasPicardComponent (Over.mk (pₕ)).hom 0 := neutralHenselGeneric b baseK f₃
  have : HasPicardComponent (Over.mk (pℚ)).hom 0 := neutralRationalExtended baseQ f₃
  let rQ := relativeDivisorBaseChangeRepresentableBy fQ baseKQ rℚ
  let rH := relativeDivisorBaseChangeRepresentableBy fH baseK rₕ
  have hqC := neutralClopen_baseChange fQ baseKQ hcQ
  have hpC := neutralClopen_baseChange fH baseK hcH
  let : IsClosedImmersion (picardComponentι (fℚ) 0).left := hcQ.1
  let : IsClosedImmersion (picardComponentι (fₕ) 0).left := hcH.1
  let : IsClosedImmersion (picardComponentι (pℚ) 0).left := hqC.1
  let : IsClosedImmersion (picardComponentι (pₕ) 0).left := hpC.1
  let : IsOpenImmersion (picardComponentι (pₕ) 0).left := hpC.2
  let : IsClosedImmersion (picardComponentι (Over.mk (pℚ)).hom 0).left := hqC.1
  let : IsClosedImmersion (picardComponentι (Over.mk (pₕ)).hom 0).left := hpC.1
  let : IsOpenImmersion (picardComponentι (Over.mk (pₕ)).hom 0).left := hpC.2
  obtain ⟨i₀, v, hi₀, hDim', _, _, hv⟩ :=
    exists_baseChanged_effectiveAbelTranslate (K := K) fQ rℚ A i y hRange
  let y₀ : 𝟙_ (Over Sη) ⟶ (Fℚ).obj Hℚ := Functor.LaxMonoidal.ε Fℚ ≫ (Fℚ).map y
  let v₀ := (Fℚ).map v
  let e := dvrHenselGenericOverIso b baseQ baseK f₃ hBase
  let D := degreeDivisorSchemeSourceIso e rH rQ
  let : ConnectedSpace (A.baseChange K).toOver.left := inferInstance
  obtain ⟨a, ha, _, hFactor⟩ :=
    exists_effectiveAbelTranslate_of_curveIso e rH rQ i₀ y₀ v₀ hv
  let β := effectiveDivisorAbelMorphism fH rₕ
  let β' := effectiveDivisorAbelMorphism p rH
  let J := Grp.mk (picardComponent fH 0)
  let P := Grp.mk (picardScheme fH)
  let ej := picardDegreeComponentBaseChangeIso fH baseK 0
  let ep := picardSchemeBaseChangeIso fH baseK
  let j := picardComponentι fH 0
  let j' := picardComponentι p 0
  have hej : IsMonHom (N := ((F).mapGrp.obj J).X) ej.hom :=
    isMonHom_picardDegreeComponentBaseChangeIso_hom_zero fH baseK
  have hep : IsMonHom (N := ((F).mapGrp.obj P).X) ep.hom :=
    isMonHom_picardSchemeBaseChangeIso_hom fH baseK
  let iₕ : Grp.mk (A.baseChange K).toOver ⟶ (F).mapGrp.obj J := a ≫ Grp.ofHom ej.hom
  let yₕ : 𝟙_ (Over Sη) ⟶ (F).obj Hₕ := y₀ ≫ D.hom
  let vₕ : (A.baseChange K).toOver ⟶ (F).obj Hₕ := v₀ ≫ D.hom
  have hβ : β' ≫ ep.hom = (F).map β := effectiveDivisorAbelMorphism_baseChange fH baseK rₕ
  have hι : ej.hom ≫ (F).map j = j' ≫ ep.hom := picardDegreeComponentBaseChangeIso_hom_comp_ι fH baseK 0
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

#print axioms dvrHenselGenericOverIso
#print axioms exists_dvrHenselGeneric_effectiveAbelTranslate

end
end SectionFive
