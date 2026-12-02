import GonalitySpecialization
import DensityTranslationIntersection
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Gonality on smooth proper families finite over the projective line
-/

open AlgebraicGeometry CategoryTheory Limits Order
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace GonalitySpecialization

noncomputable section

universe u

/-- The function-field gonality of a geometrically integral scheme over the given field. -/
def fieldMorphismGonality {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [GeometricallyIntegral f] : ℕ :=
  let _ : X.Over (Spec (.of K)) := ⟨f⟩
  let _ : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  gonality K X.functionField

section FieldExtension

variable {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (.of k)} {f' : Y ⟶ Spec (.of K)} {p : Y ⟶ X}
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
  [GeometricallyIntegral f']

/-- Extension of the coefficient field does not increase gonality. This uses preservation of
line-bundle degrees and of the dimension of global sections under field extension. -/
theorem fieldMorphismGonality_le_of_isPullback {b : Spec (.of K) ⟶ Spec (.of k)}
    (h : IsPullback p f' f b) : fieldMorphismGonality f' ≤ fieldMorphismGonality f := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective b
  let : Algebra k K := a.hom.toAlgebra
  let _ : X.Over (Spec (.of k)) := ⟨f⟩
  let _ : Y.Over (Spec (.of K)) := ⟨f'⟩
  have hX : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  have hY : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton f'
  have hS : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have hS' : SmoothOfRelativeDimension 1 f' := MorphismProperty.of_isPullback h inferInstance
  have hSmooth' : Smooth f' := SmoothOfRelativeDimension.smooth 1 _
  have hP' : IsProper f' := MorphismProperty.of_isPullback h inferInstance
  have : IsProper (X ↘ Spec (.of k)) := inferInstanceAs (IsProper f)
  have : IsProper (Y ↘ Spec (.of K)) := hP'
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 f)
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) := hS'
  have : GeometricallyIntegral (Y ↘ Spec (.of K)) := inferInstanceAs (GeometricallyIntegral f')
  have : X.IsCurveOver k := Scheme.IsCurveOver.of_smooth k X
  have : Y.IsCurveOver K := Scheme.IsCurveOver.of_smooth K Y
  have : IsRegular X := IsRegular.of_smooth f
  have : IsRegular Y := IsRegular.of_smooth f'
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  let h' : IsPullback p (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := h
  obtain ⟨L, hdeg, hrank⟩ := exists_gonal_pencil k (X := X)
  let M := (InvertibleSheaf.pullback p).obj L
  have : L.obj.IsQuasicoherent := inferInstance
  have hM : 2 ≤ Module.finrank K (Cohomology M.obj 0) := by
    exact hrank.trans_eq (finrank_cohomology_pullback_eq_of_isPullback h' L.obj 0).symm
  have hg := gonality_le_eulerDegree_of_two_sections K
    (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := K) (X := Y)) M hM
  have he : M.eulerDegree K = L.eulerDegree k := InvertibleSheaf.eulerDegree_pullback h' L
  change gonality K Y.functionField ≤ gonality k X.functionField
  rw [he, hdeg] at hg
  exact_mod_cast hg

/-- An isomorphism of coefficient fields preserves the gonality of the fibre. -/
theorem fieldMorphismGonality_eq_of_isPullback_iso {b : Spec (.of K) ⟶ Spec (.of k)}
    [IsIso b] (h : IsPullback p f' f b) :
    fieldMorphismGonality f' = fieldMorphismGonality f := by
  have : IsProper f' := MorphismProperty.of_isPullback h inferInstance
  have : SmoothOfRelativeDimension 1 f' := MorphismProperty.of_isPullback h inferInstance
  have : IsIso p := by
    rw [← h.isoPullback_hom_fst]
    infer_instance
  have h' : IsPullback (inv p) f f' (inv b) := by
    apply IsPullback.of_horiz_isIso
    constructor
    apply (cancel_epi p).mp
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, h.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact le_antisymm (fieldMorphismGonality_le_of_isPullback h)
    (fieldMorphismGonality_le_of_isPullback h')

end FieldExtension

/-- An isomorphism over a field preserves the gonality of the curve. -/
theorem fieldMorphismGonality_eq_of_isoOver {K : Type u} [Field K] {X Y : Scheme.{u}}
    {f : X ⟶ Spec (.of K)} {f' : Y ⟶ Spec (.of K)}
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    [GeometricallyIntegral f'] (e : Y ≅ X) (he : e.hom ≫ f = f') :
    fieldMorphismGonality f' = fieldMorphismGonality f :=
  fieldMorphismGonality_eq_of_isPullback_iso (b := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨by simpa only [Category.comp_id] using he⟩)

section Family

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsRegularRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]

local notation "F" => (X ↘ Spec (CommRingCat.of R))

/-- The structure morphism of the prime fibre over its residue field. -/
abbrev primeFiberStructure (p : PrimeSpectrum R) :
    primeFiber X p ⟶ Spec (.of p.asIdeal.ResidueField) := pullback.snd _ _

instance (p : PrimeSpectrum R) : GeometricallyIntegral (primeFiberStructure (X := X) p) := by
  unfold primeFiberStructure
  infer_instance

/-- The gonality of the closed fibre is at most the gonality of the generic fibre. A finite
map to the projective line supplies the cohomological finiteness for the pencil argument. -/
theorem gonality_le_of_finiteToProjectiveLine_dvr
    (j : X ⟶ projectiveLine R) [IsFinite j] [j.IsOver (Spec (.of R))] :
    fieldMorphismGonality (primeFiberStructure (X := X) (IsLocalRing.closedPoint R)) ≤
      fieldMorphismGonality (primeFiberStructure (X := X) (⊥ : PrimeSpectrum R)) := by
  let η : PrimeSpectrum R := ⊥
  let s := IsLocalRing.closedPoint R
  have hηs : η ⤳ s := (PrimeSpectrum.le_iff_specializes η s).mp bot_le
  have : Smooth F := SmoothOfRelativeDimension.smooth 1 F
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian F
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian F
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace F
  have : IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated F
  have : IsRegular X := IsRegular.of_smooth F
  let : ∀ p : PrimeSpectrum R, (primeFiber X p).Over (Spec (.of p.asIdeal.ResidueField)) :=
    fun p ↦ ⟨primeFiberStructure (X := X) p⟩
  have (p : PrimeSpectrum R) : SmoothOfRelativeDimension 1
      (primeFiber X p ↘ Spec (.of p.asIdeal.ResidueField)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
  have (p : PrimeSpectrum R) : IsProper (primeFiber X p ↘ Spec (.of p.asIdeal.ResidueField)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
  have (p : PrimeSpectrum R) : GeometricallyIntegral
      (primeFiber X p ↘ Spec (.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (GeometricallyIntegral (primeFiberStructure (X := X) p))
  have (p : PrimeSpectrum R) : IsIntegral (primeFiber X p) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (primeFiberStructure (X := X) p)
  have (p : PrimeSpectrum R) : (primeFiber X p).IsCurveOver p.asIdeal.ResidueField :=
    Scheme.IsCurveOver.of_smooth _ _
  have (p : PrimeSpectrum R) : IsRegular (primeFiber X p) := by
    have : Smooth (primeFiberStructure (X := X) p) := SmoothOfRelativeDimension.smooth 1 _
    exact IsRegular.of_smooth (primeFiberStructure (X := X) p)
  have : IsOpenImmersion (genericFiberι R ((⊥ : Ideal R).ResidueField) F) :=
    isOpenImmersion_genericFiberι R ((⊥ : Ideal R).ResidueField) F
  have hdim : ∀ x : X, coheight x ≤ 2 := by
    have hd := topologicalKrullDim_le_add_of_relativeDimensionLE (d := 1) F
    change topologicalKrullDim X ≤ topologicalKrullDim (PrimeSpectrum R) + 1 at hd
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, IsDiscreteValuationRing.ringKrullDim_eq_one] at hd
    intro x
    have hd' : topologicalKrullDim X ≤ (2 : ℕ) := hd.trans_eq (by norm_num)
    exact WithBot.coe_le_coe.mp (show (↑(coheight x) : WithBot ENat) ≤ ↑(2 : ENat) from
      (TauCeti.coheight_le_topologicalKrullDim x).trans hd')
  have hconst := isIntegrallyClosedIn_functionField_of_geometricallyIntegral
    (k := s.asIdeal.ResidueField) (X := primeFiber X s)
  change gonality s.asIdeal.ResidueField (primeFiber X s).functionField ≤
    gonality η.asIdeal.ResidueField (primeFiber X η).functionField
  apply gonality_le_of_regular_model (X := X) hηs hdim hconst
  · exact GonalityDensity.invertibleSheaf_flat_baseStalk
  · intro L n
    have := L.property
    exact finite_cohomology_of_isFinite_to_projectiveLine R j L.obj n
  · intro L p n hn
    let M := (InvertibleSheaf.pullback (pullback.fst F
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj L
    have := M.property
    have (x : CodimensionOnePoint (primeFiber X p)) :
        IsDiscreteValuationRing ((primeFiber X p).presheaf.stalk (x : primeFiber X p)) :=
      IsNormalScheme.isDiscreteValuationRing_stalk _ x.property
    exact subsingleton_cohomology_of_two_le_of_isCurveOver p.asIdeal.ResidueField M.obj n hn

end Family

#print axioms fieldMorphismGonality_le_of_isPullback
#print axioms fieldMorphismGonality_eq_of_isPullback_iso
#print axioms gonality_le_of_finiteToProjectiveLine_dvr

end
end GonalitySpecialization
