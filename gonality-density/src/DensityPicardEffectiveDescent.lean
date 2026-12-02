import DensityPicardDegreeZeroBaseChange
import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import TauCeti.AlgebraicGeometry.Descent.Representable
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Descent of a relative Picard abelian scheme along a finite flat cover

The degree-zero Picard sheaf comes with its canonical descent datum when a
scheme represents it after faithfully flat base change. An effective
datum gives the representing scheme downstairs, together with smoothness,
properness and geometric connectedness whenever they hold upstairs.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

section Sheaf

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (p : S' ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

local notation "q" => pullback.fst p f
private abbrev degreeZeroFunctor :=
  (relativePicardDegreeFppfSubfunctor f 0).toFunctor

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- A degree-zero representative after base change represents the
restriction of the original degree-zero Picard functor. -/
def picardDegreeZeroRestrictionRepresentableBy_of_pullback {Y : Over S'}
    (r : (relativePicardDegreeFppfSubfunctor q 0).toFunctor.RepresentableBy Y) :
    ((Over.map p).op ⋙ degreeZeroFunctor f).RepresentableBy Y := by
  have : IsProper q := inferInstance
  have : SmoothOfRelativeDimension 1 q := inferInstance
  have : GeometricallyConnected q := inferInstance
  let r' := r.ofIso (relativePicardDegreeZeroFppfSheafIso q).symm
  let e := (sheafToPresheaf _ _).mapIso (relativePicardDegreeZeroFppfSheafBaseChangeIso f p)
  exact r'.ofIso (Functor.isoWhiskerRight e (forget AddCommGrpCat) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Over.map p).op (relativePicardDegreeZeroFppfSheafIso f))

variable [Surjective p] [Flat p] [IsFinite p] [LocallyOfFinitePresentation p]

set_option backward.isDefEq.respectTransparency false in
/-- An effective descent datum for a degree-zero Picard representative
gives the actual degree-zero representative downstairs. -/
def picardDegreeZeroRepresentableBy_of_effective_fppf_descent
    {Y : Over S'} (r : ((Over.map p).op ⋙ degreeZeroFunctor f).RepresentableBy Y) {P : Over S}
    (e : (DescentDatum.baseChange p P).Hom r.descentDatum) [IsIso e.hom] :
    (degreeZeroFunctor f).RepresentableBy P := by
  have hF (T : Over S) : Presieve.IsSheafFor (degreeZeroFunctor f) (.singleton ((Over.mapPullbackAdj p).counit.app T)) :=
    (isSheaf_relativePicardDegreeFppfSubfunctor f 0).isSheafFor _
      (p.generate_singleton_counit_mem_fppfTopology_over T)
  exact r.descend hF e

end Sheaf

section Geometry

variable {S S' : Scheme.{u}} (p : S' ⟶ S)
  [Surjective p] [Flat p] [QuasiCompact p]
  {P : Over S} {Y : Over S'}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A quasi-compact faithfully flat cover detects smoothness, properness, and
geometric connectedness of a scheme over the base. -/
theorem proper_smooth_geometricallyConnected_of_isIso_after_fpqc
    (e : (Over.pullback p).obj P ⟶ Y) [IsIso e]
    [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom] :
    IsProper P.hom ∧ Smooth P.hom ∧ GeometricallyConnected P.hom := by
  have : IsIso e.left := (Over.forget S').map_isIso e
  have hface : e.left ≫ Y.hom = pullback.snd P.hom p := Over.w e
  have hProperBC : IsProper (pullback.snd P.hom p) := hface ▸ inferInstanceAs (IsProper (e.left ≫ Y.hom))
  have hSmoothBC : Smooth (pullback.snd P.hom p) := hface ▸ inferInstanceAs (Smooth (e.left ≫ Y.hom))
  have hGeometricBC : GeometricallyConnected (pullback.snd P.hom p) :=
    hface ▸ inferInstanceAs (GeometricallyConnected (e.left ≫ Y.hom))
  have hP : IsProper P.hom :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsProper)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := p)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hProperBC
  have hSm : Smooth P.hom :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Smooth)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := p)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hSmoothBC
  have : MorphismProperty.DescendsAlong @GeometricallyConnected.{u} @Surjective := by
    rw [GeometricallyConnected.eq_geometrically]
    exact geometrically_descendsAlong_surjective _ fun a _ _ _ _ ↦
      a.surjective.connectedSpace a.continuous
  have hGC : GeometricallyConnected P.hom :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @GeometricallyConnected)
      (Q := @Surjective) (g := p) inferInstance hGeometricBC
  exact ⟨hP, hSm, hGC⟩

omit [QuasiCompact p] in
/-- A finite faithfully flat cover detects the abelian-scheme properties. -/
theorem proper_smooth_geometricallyConnected_of_isIso_after_finite_flat [IsFinite p]
    (e : (Over.pullback p).obj P ⟶ Y) [IsIso e]
    [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom] :
    IsProper P.hom ∧ Smooth P.hom ∧ GeometricallyConnected P.hom :=
  proper_smooth_geometricallyConnected_of_isIso_after_fpqc p e

end Geometry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The effective finite faithfully flat descent of an abelian Picard
representative is the canonical abelian Picard scheme downstairs. -/
theorem exists_picardComponentZeroAbelianScheme_of_effective_fppf_descent
    {X S S' : Scheme.{u}} (f : X ⟶ S) (p : S' ⟶ S)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    [Surjective p] [Flat p] [IsFinite p] [LocallyOfFinitePresentation p]
    {Y : Over S'} [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    (r : ((Over.map p).op ⋙ degreeZeroFunctor f).RepresentableBy Y) {P : Over S}
    (e : (DescentDatum.baseChange p P).Hom r.descentDatum) [IsIso e.hom] :
    ∃ A : AbelianScheme S, Nonempty ((degreeZeroFunctor f).RepresentableBy A.toOver) := by
  let rep := picardDegreeZeroRepresentableBy_of_effective_fppf_descent f p r e
  let : HasPicardComponent f 0 := rep.isRepresentable
  obtain ⟨hProper, hSmooth, hGeom⟩ :=
    proper_smooth_geometricallyConnected_of_isIso_after_finite_flat p e.hom
  let i := (picardComponentRepresentableBy f 0).uniqueUpToIso rep
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso i).hom)
  have h₀ : i.hom.left ≫ P.hom = (picardComponent f 0).hom := Over.w i.hom
  have : IsProper (picardComponent f 0).hom := h₀ ▸ inferInstanceAs (IsProper (i.hom.left ≫ P.hom))
  have : Smooth (picardComponent f 0).hom := h₀ ▸ inferInstanceAs (Smooth (i.hom.left ≫ P.hom))
  have : GeometricallyConnected (picardComponent f 0).hom :=
    h₀ ▸ inferInstanceAs (GeometricallyConnected (i.hom.left ≫ P.hom))
  exact ⟨⟨picardComponent f 0, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨picardComponentRepresentableBy f 0⟩⟩

#print axioms picardDegreeZeroRestrictionRepresentableBy_of_pullback
#print axioms picardDegreeZeroRepresentableBy_of_effective_fppf_descent
#print axioms proper_smooth_geometricallyConnected_of_isIso_after_finite_flat
#print axioms proper_smooth_geometricallyConnected_of_isIso_after_fpqc
#print axioms exists_picardComponentZeroAbelianScheme_of_effective_fppf_descent

end
end GonalityDensity
