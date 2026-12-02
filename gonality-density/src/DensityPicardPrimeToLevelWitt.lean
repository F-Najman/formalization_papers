import DensityPicardWittAbelianScheme
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The Witt Picard model for curves over the prime-to-level ring

The coefficient ring `ℤ[1/N]` maps to the unramified geometric Witt DVR
at every prime not dividing `N`. A smooth proper integral curve model at
that place, together with its finite map to the projective line, gives
the actual relative Picard abelian scheme there.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

variable (p N : ℕ) [Fact p.Prime]

local notation "W" => geometricWittDVR p
local notation "R" => Localization.Away (N : ℤ)

/-- A level prime to `p` is a unit in `W(𝔽̄_p)`. -/
theorem isUnit_natCast_geometricWittDVR (hN : Nat.Coprime p N) : IsUnit (N : W) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change (WittVector.constantCoeff : W →+* AlgebraicClosure (ZMod p)) (N : W) ≠ 0
  rw [map_natCast]
  exact (not_congr (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p N)).mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hN)

/-- The prime-to-level coefficient ring maps canonically to the
unramified geometric Witt DVR at every prime away from the level. -/
def primeToLevelToGeometricWittDVR (hN : Nat.Coprime p N) : R →+* W :=
  IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom W) (by
    simpa using isUnit_natCast_geometricWittDVR p N hN)

section CurveModel

variable (hN : Nat.Coprime p N) {C : Scheme.{0}}
  [C.Over (Spec (.of (Localization.Away (N : ℤ))))]
  (π : C ⟶ projectiveLine (Localization.Away (N : ℤ))) [IsFinite π]
  [π.IsOver (Spec (.of (Localization.Away (N : ℤ))))]

local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "s" => Spec.map (CommRingCat.ofHom (primeToLevelToGeometricWittDVR p N hN))
local notation "q" => pullback.fst s f

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- A smooth proper geometrically integral model at a prime away from the
level has its actual relative Picard abelian scheme over the geometric
Witt DVR. Only the curve after this base change needs to be smooth. -/
theorem exists_picardComponentZeroAbelianScheme_primeToLevel_witt
    [IsProper q] [SmoothOfRelativeDimension 1 q] [GeometricallyIntegral q] :
    ∃ A : AbelianScheme (Spec (.of W)),
      Nonempty ((relativePicardDegreeFppfSubfunctor q 0).toFunctor.RepresentableBy A.toOver) := by
  let : Algebra R W := (primeToLevelToGeometricWittDVR p N hN).toAlgebra
  let Y := pullback s f
  let : Y.Over (Spec (.of W)) := ⟨q⟩
  have hpb : IsPullback (pullback.snd s f) (Y ↘ Spec (.of W)) f (Spec.algebraMap R W) :=
    (IsPullback.of_hasPullback s f).flip
  have : IsProper (Y ↘ Spec (.of W)) := inferInstanceAs (IsProper q)
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of W)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 q)
  have : GeometricallyIntegral (Y ↘ Spec (.of W)) := inferInstanceAs (GeometricallyIntegral q)
  obtain ⟨j, hj, hjo⟩ := exists_finite_to_projectiveLine_of_affine_baseChange hpb π
  exact ⟨picardComponentZeroAbelianScheme_of_wittVector p j,
    ⟨picardComponentZeroAbelianScheme_of_wittVector_representableBy p j⟩⟩

end CurveModel

#print axioms isUnit_natCast_geometricWittDVR
#print axioms primeToLevelToGeometricWittDVR
#print axioms exists_picardComponentZeroAbelianScheme_primeToLevel_witt

end
end GonalityDensity
