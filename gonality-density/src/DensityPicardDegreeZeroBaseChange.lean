import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Fibre comparison for the relative degree-zero Picard scheme

The representing scheme in degree zero commutes with every scheme base
change, using the canonical comparison of the degree-zero fppf sheaves.
This applies to generic, special and geometric fibres.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardComponent f 0]

private abbrev baseChangedCurveMap := pullback.fst g f

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The represented degree-zero Picard functor of the base-changed curve is
represented by the base change of the original degree-zero Picard scheme. -/
def picardDegreeZeroComponentBaseChangeRepresentableBy :
    (relativePicardDegreeFppfSubfunctor (baseChangedCurveMap f g) 0).toFunctor.RepresentableBy
      ((Over.pullback g).obj (picardComponent f 0)) := by
  let q := baseChangedCurveMap f g
  have hpb : IsPullback (pullback.snd g f) q f g := (IsPullback.of_hasPullback g f).flip
  have : IsProper q := MorphismProperty.of_isPullback hpb inferInstance
  have : SmoothOfRelativeDimension 1 q := MorphismProperty.of_isPullback hpb inferInstance
  have : GeometricallyConnected q := MorphismProperty.of_isPullback hpb inferInstance
  let r := (picardComponentRepresentableBy f 0).ofIso (relativePicardDegreeZeroFppfSheafIso f).symm
  exact (relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy f g r).ofIso
    (relativePicardDegreeZeroFppfSheafIso q)

/-- Base change preserves existence of the degree-zero Picard scheme. -/
theorem hasPicardComponent_zero_baseChange :
    HasPicardComponent (baseChangedCurveMap f g) 0 :=
  (picardDegreeZeroComponentBaseChangeRepresentableBy f g).isRepresentable

noncomputable instance baseChangedHasPicardComponent_zero :
    HasPicardComponent (baseChangedCurveMap f g) 0 :=
  hasPicardComponent_zero_baseChange f g

/-- The canonical comparison of the degree-zero Picard fibre with the
degree-zero Picard scheme of the curve fibre. -/
def picardDegreeZeroComponentBaseChangeIso :
    picardComponent (baseChangedCurveMap f g) 0 ≅ ((Over.pullback g).obj (picardComponent f 0)) := by
  let r := picardComponentRepresentableBy (baseChangedCurveMap f g) 0
  let r' := picardDegreeZeroComponentBaseChangeRepresentableBy f g
  let a := r'.homEquiv.symm (r.homEquiv (𝟙 _))
  let b := r.homEquiv.symm (r'.homEquiv (𝟙 _))
  refine ⟨a, b, ?_, ?_⟩
  · apply r.homEquiv.injective
    rw [r.homEquiv_comp, Equiv.apply_symm_apply, ← r'.homEquiv_eq, Equiv.apply_symm_apply]
  · apply r'.homEquiv.injective
    rw [r'.homEquiv_comp, Equiv.apply_symm_apply, ← r.homEquiv_eq, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison of representing schemes preserves the
represented degree-zero classes. -/
theorem picardDegreeZeroComponentBaseChangeIso_inv_homEquiv {T : Over S'}
    (a : T ⟶ (Over.pullback g).obj (picardComponent f 0)) :
    (picardComponentRepresentableBy (baseChangedCurveMap f g) 0).homEquiv
        (a ≫ (picardDegreeZeroComponentBaseChangeIso f g).inv) =
      (picardDegreeZeroComponentBaseChangeRepresentableBy f g).homEquiv a := by
  rw [picardDegreeZeroComponentBaseChangeIso,
    (picardComponentRepresentableBy (baseChangedCurveMap f g) 0).homEquiv_comp,
    Equiv.apply_symm_apply, ← (picardDegreeZeroComponentBaseChangeRepresentableBy f g).homEquiv_eq a]

#print axioms picardDegreeZeroComponentBaseChangeRepresentableBy
#print axioms hasPicardComponent_zero_baseChange
#print axioms picardDegreeZeroComponentBaseChangeIso
#print axioms picardDegreeZeroComponentBaseChangeIso_inv_homEquiv

end
end GonalityDensity
