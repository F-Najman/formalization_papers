import DensityPicardEtaleAbelianScheme
import DensityPicardFiniteFieldOfDefinition

/-!
# A finite étale Picard model over a Henselian base

A marked affine étale neighbourhood of a Henselian local ring receives
a finite étale Henselian local refinement. Its marked geometric closed
point lifts by smoothness. Pullback along that refinement gives the
actual neutral Picard functor over a finite faithfully flat cover.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
  [PerfectField (ResidueField R)] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]
  (π : X ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => X ↘ Spec (CommRingCat.of R)
local notation "F" => Subfunctor.toFunctor (relativePicardDegreeFppfSubfunctor f 0)

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The actual degree-zero Picard functor of a finite-to-projective-line
smooth proper curve over a Noetherian Henselian local base with perfect
residue field has an abelian representative after a finite étale
Henselian local extension. -/
theorem exists_picardZeroRestriction_over_henselian_finiteEtale :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (_ : HenselianLocalRing B)
      (J : AbelianScheme (Spec (.of B))),
      Nonempty (((Over.map (Spec.algebraMap R B)).op ⋙ F).RepresentableBy J.toOver) := by
  let κ := ResidueField R
  let Ω := AlgebraicClosure κ
  have : IsScalarTower R κ Ω := inferInstance
  have : IsLocalHom (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R κ Ω]
    infer_instance
  obtain ⟨A, _, _, hEt, _, g, _, J, ⟨e⟩, _, _⟩ :=
    exists_picardScheme_abelianScheme_and_properAbel_at_etaleStage π Ω
  let a := Spec.algebraMap R A
  let t := (StrictHenselization.toTarget R Ω).comp g
  let u := Spec.map (CommRingCat.ofHom t.toRingHom)
  have hu : u ≫ a = Spec.algebraMap κ Ω ≫ CommRingCat.localClosedPoint (.of R) := by
    change Spec.map (CommRingCat.ofHom t.toRingHom) ≫ Spec.algebraMap R A =
      Spec.algebraMap κ Ω ≫ Spec.map (CommRingCat.ofHom (algebraMap R κ))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact t.commutes r
  have : Etale a := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hEt)
  have : Smooth a := inferInstance
  obtain ⟨B, _, _, hEtB, hFinB, _, j, v, hv, _⟩ :=
    exists_finiteEtale_lift_of_smooth_geometricSpecialPoint R Ω a u hu
  let b := Spec.algebraMap R B
  let G := J.baseChange v
  let r := (Over.mapPullbackAdj v).representableByComp e
  let r' := r.ofIso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.op (Over.mapComp v a)) F)
  have rG : ((Over.map b).op ⋙ F).RepresentableBy G.toOver := by
    have h : v ≫ a = b := hv
    rw [← h]
    exact r'
  exact ⟨B, inferInstance, inferInstance, hEtB, hFinB, inferInstance, G, ⟨rG⟩⟩

#print axioms exists_picardZeroRestriction_over_henselian_finiteEtale

end
end GonalityDensity
