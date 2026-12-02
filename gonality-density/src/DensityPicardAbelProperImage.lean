import DensityPicardAbelSurjective
import DensityPicardDivisorConnected
import DensityPicardRepresentability

/-!
# Universal closedness and geometric connectedness of Picard components

In degree at least the genus, the surjective Abel map transfers both
properties from the actual proper degree-divisor representative. A
relative degree class translates the same conclusions to degree zero.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "Pic" d => (relativePicardDegreeFppfSubfunctor f d)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A representative of degree at least the fibre genera is universally
closed and geometrically connected over the base. -/
theorem universallyClosed_and_geometricallyConnected_picardRepresentative
    (d : ℕ) (hd : ∀ x : S, residueFibreGenus f x ≤ d) {P : Over S}
    (rP : (Pic d).toFunctor.RepresentableBy P) :
    UniversallyClosed P.hom ∧ GeometricallyConnected P.hom := by
  have hreps (n : ℕ) : ∃ H : Over S,
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy H) := by
    obtain ⟨H, hH⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine π n
    exact ⟨H, hH⟩
  choose H hH using hreps
  let r (n : ℕ) := (hH n).some
  let a := effectiveDivisorComponentAbelMorphism f (r d) rP
  have : Surjective a.left := surjective_effectiveDivisorComponentAbelMorphism (r d) rP hd
  have : IsProper (H d).hom := isProper_singleDegreeDivisorRepresentative f d (r d)
  have : GeometricallyConnected (H d).hom := geometricallyConnected_degreeDivisorRepresentative f H r d
  have : UniversallyClosed (a.left ≫ P.hom) := (Over.w a).symm ▸
    inferInstanceAs (UniversallyClosed (H d).hom)
  have : GeometricallyConnected (a.left ≫ P.hom) := (Over.w a).symm ▸
    inferInstanceAs (GeometricallyConnected (H d).hom)
  exact ⟨UniversallyClosed.of_comp_surjective a.left P.hom,
    geometricallyConnected_of_surjective_comp P.hom a.left⟩

include π in
set_option backward.isDefEq.respectTransparency false in
/-- A degree-`d` base class for `d` at least the genus transfers both
proper-image properties to the canonical degree-zero representative. -/
theorem universallyClosed_and_geometricallyConnected_picardComponent_zero
    [HasPicardComponent f 0] (d : ℕ) (hd : ∀ x : S, residueFibreGenus f x ≤ d)
    (θ : (Pic d).toFunctor.obj (op (Over.mk (𝟙 S)))) :
    UniversallyClosed (picardComponent f 0).hom ∧ GeometricallyConnected (picardComponent f 0).hom :=
  universallyClosed_and_geometricallyConnected_picardRepresentative π d hd
    ((picardComponentRepresentableBy f 0).ofIso (picardDegreeTwistIso f θ))

#print axioms universallyClosed_and_geometricallyConnected_picardRepresentative
#print axioms universallyClosed_and_geometricallyConnected_picardComponent_zero

end
end GonalityDensity
