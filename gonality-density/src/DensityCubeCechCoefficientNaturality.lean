import DensityCubeUnitCechPullback

/-! # Naturality of Čech restriction in the sheaf of coefficients -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    (g : Y ⟶ X) (hg : g ≫ (X ↘ Spec (.of R)) = Y ↘ Spec (.of R))
    {ι : Type u} (U : ι → X.Opens)

local notation "V" => fun i ↦ g ⁻¹ᵁ U i
local notation "P" L => (sectionsBasePresheafFunctor R).obj L
local notation "PB" => Scheme.Modules.pullback g
local notation "cmap" f => (sectionsBasePresheafFunctor R).map f

set_option maxHeartbeats 2600000 in
/-- The usual geometric restriction is natural in the coefficient sheaf, on the native Čech
complexes themselves. -/
theorem fullCubeCechPullback_naturality {M N : X.Modules} (f : M ⟶ N) :
    fullCubeCechPullback g hg M U ≫ (cechComplexFunctor (V)).map (cmap ((PB).map f)) =
      (cechComplexFunctor U).map (cmap f) ≫ fullCubeCechPullback g hg N U := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  apply cechTupleComponent_ext
  intro t
  let A := ∏ᶜ fun j ↦ U (t j)
  let B := ∏ᶜ fun j ↦ (V) (t j)
  have hA (j : Fin (n + 1)) : A ≤ U (t j) := leOfHom (Pi.π _ j)
  have hB : B ≤ g ⁻¹ᵁ A := (g.preimage_finite_product fun j ↦ U (t j)).ge
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  have hL := cechTupleComponent_map_coefficients (V) (cmap ((PB).map f)) n t B
    (fun j ↦ leOfHom (Pi.π _ j)) (((fullCubeCechPullback g hg M U).f n).hom s)
  have hL' := cechTupleComponent_fullCubeCechPullback g hg M U n t A hA B hB s
  have hR := cechTupleComponent_fullCubeCechPullback g hg N U n t A hA B hB
    ((((cechComplexFunctor U).map (cmap f)).f n).hom s)
  have hR' := cechTupleComponent_map_coefficients U (cmap f) n t A hA s
  exact hL.trans ((congrArg _ hL').trans
    ((g.pullbackSectionsLE_naturality M A B hB f (cechTupleComponent U (P M) t A hA s)).trans
      ((congrArg _ hR'.symm).trans hR.symm)))

/-- Restriction for a trivialized sheaf is conjugate to restriction of regular functions. -/
theorem fullCubeCechPullback_comp_trivialization {M : X.Modules} (e : M ≅ 𝟙_ X.Modules) :
    fullCubeCechPullback g hg M U ≫
      (cechComplexFunctor (V)).map (cmap (((PB).mapIso e ≪≫ pullbackObjUnitIso g).hom)) =
    (cechComplexFunctor U).map (cmap e.hom) ≫ fullCubeUnitCechPullback g hg U := by
  rw [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Functor.map_comp, ← Category.assoc,
    fullCubeCechPullback_naturality, Category.assoc, fullCubeUnitCechPullback]

#print axioms fullCubeCechPullback_naturality
#print axioms fullCubeCechPullback_comp_trivialization

end
end GonalityDensity
