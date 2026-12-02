import DensityMordellLangFaithfulChartPoint
import Mathlib.AlgebraicGeometry.FunctionField

open CategoryTheory AlgebraicGeometry

namespace GonalityDensity

universe u

/-- Injecting an integral affine chart into a field produces exactly the
generic point of the ambient integral scheme. -/
theorem affineChartFieldPoint_closedPoint_eq_generic
    {L : Type u} [Field L] {Y : Scheme.{u}} [IsIntegral Y]
    {W : Y.Opens} [Nonempty W] (hW : IsAffineOpen W) (f : Γ(Y,W) →+* L)
    (hf : Function.Injective f) :
    affineChartFieldPoint hW f (IsLocalRing.closedPoint L) = genericPoint Y := by
  have h : Spec.map (CommRingCat.ofHom f) (IsLocalRing.closedPoint L) =
      genericPoint (Spec Γ(Y,W)) := by
    have hc : IsLocalRing.closedPoint L = (⊥ : PrimeSpectrum L) := Subsingleton.elim _ _
    rw [genericPoint_eq_bot_of_affine, hc]
    apply PrimeSpectrum.ext
    change Ideal.comap f ⊥ = ⊥
    ext r
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun h => hf (h.trans (map_zero f).symm), fun h => h ▸ map_zero f⟩
  change hW.fromSpec (Spec.map (CommRingCat.ofHom f) (IsLocalRing.closedPoint L)) = _
  rw [h]
  exact genericPoint_eq_of_isOpenImmersion hW.fromSpec

end GonalityDensity

#print axioms GonalityDensity.affineChartFieldPoint_closedPoint_eq_generic
