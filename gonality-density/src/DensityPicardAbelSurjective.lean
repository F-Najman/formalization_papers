import DensityPicardDegreeComponentOpen
import DensityPicardGeometricDivisorEffectivity

/-!
# Surjectivity of the relative Abel morphism in degree at least the genus

A geometric Picard class of degree at least the fibre genus is the class
of a relative effective divisor. This gives a surjective Abel map to any
represented degree component, without requiring representability of the
whole Picard functor.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

section AbelMorphism

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

local notation "Pic" d => relativePicardDegreeFppfSubfunctor f d

variable {d : ℕ} {H P : Over S}
  (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
  (rP : (relativePicardDegreeFppfSubfunctor f (d : ℤ)).toFunctor.RepresentableBy P)

include r rP in
set_option maxHeartbeats 500000 in
/-- The Abel morphism into any representative of the degree component. -/
def effectiveDivisorComponentAbelMorphism : H ⟶ P := by
  let D := r.homEquiv (𝟙 H)
  let c := effectiveDivisorPicardClass f (T := H) (d := d) D
  have hc : c ∈ (Pic d).obj (op H) := effectiveDivisorPicardClass_mem_degree f D
  let z : (Pic d).toFunctor.obj (op H) := ⟨c, hc⟩
  exact (@rP.homEquiv H).symm z

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
@[simp]
theorem homEquiv_comp_effectiveDivisorComponentAbelMorphism {T : Over S} (g : T ⟶ H) :
    (rP.homEquiv (g ≫ effectiveDivisorComponentAbelMorphism f (d := d) r rP)).val =
      effectiveDivisorPicardClass f (T := T) (d := d) (r.homEquiv g) := by
  rw [rP.homEquiv_comp, effectiveDivisorComponentAbelMorphism, Equiv.apply_symm_apply]
  change (relativePicardFppfSheaf f).obj.map g.op _ = _
  rw [effectiveDivisorPicardClass_map, ← r.homEquiv_comp, Category.comp_id]

end AbelMorphism

section Relative

variable {R : Type u} [CommRing R] {C : Scheme.{u}}
  [C.Over (Spec (.of R))] [IsProper (C ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "PicF" => (relativePicardFppfSheaf f)
local notation "Pic" d => relativePicardDegreeFppfSubfunctor f d

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The actual Abel morphism to any represented degree component is
surjective when the degree is at least the genus of every fibre. -/
theorem surjective_effectiveDivisorComponentAbelMorphism
    {d : ℕ} {H P : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    (rP : (relativePicardDegreeFppfSubfunctor f (d : ℤ)).toFunctor.RepresentableBy P)
    (hd : ∀ x : S, residueFibreGenus f x ≤ d) :
    Surjective (effectiveDivisorComponentAbelMorphism f r rP).left := by
  refine ⟨fun y ↦ ?_⟩
  let K := AlgebraicClosure (P.left.residueField y)
  let a := P.left.fromSpecAlgebraicClosure y
  let s : Spec (.of K) ⟶ S := a ≫ P.hom
  let T : Over S := Over.mk s
  let b : T ⟶ P := Over.homMk a rfl
  let z := rP.homEquiv b
  obtain ⟨D, hD⟩ := exists_effectiveDivisor_of_geometric_picardDegree s (hd _) z.val z.property
  let g := r.homEquiv.symm D
  let A := effectiveDivisorComponentAbelMorphism f r rP
  have hga : g ≫ A = b := by
    apply rP.homEquiv.injective
    apply Subtype.ext
    rw [homEquiv_comp_effectiveDivisorComponentAbelMorphism, Equiv.apply_symm_apply]
    exact hD
  refine ⟨g.left (default : Spec (.of K)), ?_⟩
  change (g ≫ A).left (default : Spec (.of K)) = y
  rw [hga]
  exact P.left.fromSpecAlgebraicClosure_apply y _

end Relative

#print axioms effectiveDivisorComponentAbelMorphism
#print axioms surjective_effectiveDivisorComponentAbelMorphism

end
end GonalityDensity
