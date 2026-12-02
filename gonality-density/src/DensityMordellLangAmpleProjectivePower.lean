import DensityMordellLangAmpleCoordinateSystem
import DensityMordellLangSectionProjectiveOver
import DensityMordellLangSectionProjectiveTwist
import DensityMordellLangProjectiveHilbertPowers

/-!
# Projective powers of ample classes on proper schemes

A finite ample coordinate system gives an immersion into projective
space over the field. Properness closes the immersion. The twisting
line comparison identifies its hyperplane class with the chosen
positive power of the ample class.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "P[" d "]" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin ((d : ℕ) + 1) → k))

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a proper scheme over a field, an ample class has an actual
positive power giving a closed projective embedding over that field. -/
theorem exists_ample_projectivePower_over [IsProper (X ↘ S)]
    {a : LineBundleClass X} (ha : a.IsAmple) :
    ∃ (r : ℕ) (_ : 0 < r) (N : ℕ) (e : X ⟶ P[N]), IsClosedImmersion e ∧ e.IsOver S ∧
      a ^ r = LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1)) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  have : CompactSpace X := ha.compactSpace
  have : QuasiSeparatedSpace X := ha.quasiSeparatedSpace
  obtain ⟨r, hr, B, hB, I, hI, s, J, c, hC, hAff, hSurj⟩ :=
    exists_ample_power_coordinate_system (k := k) L ha
  have hCover : (⨆ i, B.obj.nonvanishingLocus (s i)) = ⊤ := by
    apply le_antisymm le_top
    exact hC.ge.trans (iSup_le (fun j => le_iSup (fun i => B.obj.nonvanishingLocus (s i)) (c j)))
  let f := sectionProjectiveMap (k := k) B s hCover
  let Q := Proj (MvPolynomial.homogeneousSubmodule I k)
  have hfOver : f.IsOver S := sectionProjectiveMap_isOver (k := k) B s hCover
  have hfImm : IsImmersion f := isImmersion_sectionProjectiveMap_of_affine_generators
    (k := k) B s hCover c hC hAff hSurj
  have hfComp : f ≫ Q ↘ S = X ↘ S := hfOver.comp_over
  have : IsProper (f ≫ Q ↘ S) := by
    rw [hfComp]
    infer_instance
  have hfProper : IsProper f := IsProper.of_comp f (Q ↘ S)
  have hf : IsClosedImmersion f := IsClosedImmersion.of_isPreimmersion f f.isClosedMap.isClosed_range
  obtain ⟨N, g, hg, hgOver, hgTwist⟩ := exists_symmetric_embedding_preserving_twist k I
  refine ⟨r, hr, N, f ≫ g, inferInstance, inferInstance, ?_⟩
  rw [← LineBundleClass.pullback_comp, hgTwist]
  rw [show LineBundleClass.pullback f (LineBundleClass.mk (polynomialTwistingLine k I)) =
    LineBundleClass.mk B from pullback_polynomialTwistingLine_sectionProjectiveMap (k := k) B s hCover, hB]

theorem hasProjectivePower_of_isAmple [IsProper (X ↘ S)]
    {a : LineBundleClass X} (ha : a.IsAmple) : HasProjectivePower (k := k) a := by
  obtain ⟨r, hr, N, e, he, _, h⟩ := exists_ample_projectivePower_over (k := k) ha
  exact ⟨r, hr, N, e, he, h⟩

end
end GonalityDensity

#print axioms GonalityDensity.exists_ample_projectivePower_over
#print axioms GonalityDensity.hasProjectivePower_of_isAmple
