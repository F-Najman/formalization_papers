import DensitySliceProjective
import TauCeti.AlgebraicGeometry.Grassmannian.Plucker
import TauCeti.AlgebraicGeometry.Grassmannian.RankOne
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Projectivity from a monic map to the Grassmannian of section quotients -/

open AlgebraicGeometry CategoryTheory
open TauCeti
open Scheme

namespace GonalityDensity

universe u

noncomputable section

open Module.Grassmannian

variable (K : Type u) [Field K] (M : Type u) [AddCommGroup M] [Module K M] [Module.Finite K M]
  (d : ℕ)

local notation "G" => Module.Grassmannian.scheme K M d
local notation "g" => Module.Grassmannian.toSpec K M d

local instance sectionGrassmannianOver : (G).Over (Spec (.of K)) := ⟨g⟩

/-- The Plücker morphism and the rank-one Grassmannian comparison exhibit the
Grassmannian of finite-rank section quotients as projective. -/
theorem sectionGrassmannian_isProjectiveOver : Scheme.IsProjectiveOver K (X := G) := by
  let W := ⋀[K]^d M
  let e : G ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K W) :=
    pluckerHom K M d ≫ (toProjIso K (M := W)).hom
  have he : IsClosedImmersion e := inferInstanceAs
    (IsClosedImmersion (pluckerHom K M d ≫ (toProjIso K (M := W)).hom))
  have heOver : e.IsOver (Spec (.of K)) := ⟨by
    change e ≫ Proj.toSpecCoeff _ = g
    dsimp only [e]
    rw [Category.assoc, Proj.toSpecCoeff_homogeneousSubmodule,
      toProjIso_hom_projToSpec, pluckerHom_toSpec]⟩
  exact ⟨⟨W, inferInstance, inferInstance, inferInstance, e, he, heOver⟩⟩

/-- A proper parameter determined by its rank-`d` section quotients is projective
once the classifying Grassmannian map is a monomorphism. -/
theorem isProjectiveOver_of_mono_to_sectionGrassmannian {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    (j : Y ⟶ G) [Mono j] [j.IsOver (Spec (.of K))] :
    Y.IsProjectiveOver K := by
  have : Scheme.IsProjectiveOver K (X := G) := sectionGrassmannian_isProjectiveOver K M d
  have : IsProper (j ≫ g) := by
    change IsProper (j ≫ (G ↘ Spec (.of K)))
    rw [comp_over j (Spec (.of K))]
    infer_instance
  have hj : IsClosedImmersion j :=
    (IsClosedImmersion.iff_isProper_and_mono j).mpr ⟨IsProper.of_comp j g, inferInstance⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion (X := Y) (Y := G) K j

#print axioms sectionGrassmannian_isProjectiveOver
#print axioms isProjectiveOver_of_mono_to_sectionGrassmannian

end
end GonalityDensity
