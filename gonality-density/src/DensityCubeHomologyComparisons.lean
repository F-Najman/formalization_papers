import DensityCubeBiprodTransfer
import DensityCubeOrderedModels
import TauCeti.Algebra.Homology.Functor.Extend

/-! # From ordinary geometric cochains to the cohomology of bounded scalar extensions -/

open CategoryTheory Limits ComplexShape HomologicalComplex
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R S : Type u} [CommRing R] [CommRing S]

section Extension

variable (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.Additive] (n : ℕ)

local notation "FN" => F.mapHomologicalComplex (up ℕ)
local notation "FZ" => F.mapHomologicalComplex (up ℤ)
local notation "HN" => (homologyFunctor (ModuleCat S) (up ℕ) n)
local notation "HZ" => (homologyFunctor (ModuleCat S) (up ℤ) (n : ℤ))
local notation "Ext" => embeddingUpNat.extendFunctor (ModuleCat R)

/-- Cohomology in a nonnegative degree is preserved when extending the cochain indexing
by zero to the integers, before or after any additive coefficient functor. -/
def extendedCechHomologyIso : (Ext) ⋙ (FZ) ⋙ (HZ) ≅ (FN) ⋙ (HN) :=
  NatIso.ofComponents (fun K ↦
    homologyMapIso (F.mapHomologicalComplexExtendObjIso embeddingUpNat K) (n : ℤ) ≪≫
      extendHomologyIso ((FN).obj K) embeddingUpNat (embeddingUpNat_f n))
    (fun {K L} φ ↦ by
      change homologyMap ((FZ).map (extendMap φ embeddingUpNat)) (n : ℤ) ≫
          homologyMap (F.mapHomologicalComplexExtendObjIso embeddingUpNat L).hom (n : ℤ) ≫
            (extendHomologyIso ((FN).obj L) embeddingUpNat (embeddingUpNat_f n)).hom =
        (homologyMap (F.mapHomologicalComplexExtendObjIso embeddingUpNat K).hom (n : ℤ) ≫
          (extendHomologyIso ((FN).obj K) embeddingUpNat (embeddingUpNat_f n)).hom) ≫
          homologyMap ((FN).map φ) n
      rw [← Category.assoc, ← homologyMap_comp,
        F.mapHomologicalComplexExtendObjIso_hom_naturality, homologyMap_comp,
        Category.assoc, extendHomologyIso_hom_naturality, Category.assoc])

end Extension

section Ordered

variable (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.Additive] (n : ℕ)
    {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {Y₁ Y₂ : Scheme.{u}} [Y₁.Over (Spec (.of R))] [Y₂.Over (Spec (.of R))]
    (g₁ : Y₁ ⟶ X) (hg₁ : g₁ ≫ (X ↘ Spec (.of R)) = Y₁ ↘ Spec (.of R))
    (g₂ : Y₂ ⟶ X) (hg₂ : g₂ ≫ (X ↘ Spec (.of R)) = Y₂ ↘ Spec (.of R))
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (M : X.Modules)

local notation "PB" g => Scheme.Modules.pullback g
local notation "E" => fullCubeCechHomotopyEquiv (R := R)
local notation "FN" => F.mapHomologicalComplex (up ℕ)
local notation "FZ" => F.mapHomologicalComplex (up ℤ)
local notation "HN" => homologyFunctor (ModuleCat S) (up ℕ) n
local notation "HZ" => homologyFunctor (ModuleCat S) (up ℤ) (n : ℤ)
local notation "H" φ => HomologicalComplex.homologyMap φ (n : ℤ)

private theorem orderedCubeCechPullback_homology_square
    {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    (g : Y ⟶ X) (hg : g ≫ (X ↘ Spec (.of R)) = Y ↘ Spec (.of R)) :
    (HZ).map ((FZ).map (orderedCubeCechPullback U M g hg)) ≫
        ((F.mapHomotopyEquiv ((E) (fun i ↦ g ⁻¹ᵁ U i) ((PB g).obj M))).toHomologyIso (n : ℤ)).inv =
      ((F.mapHomotopyEquiv ((E) U M)).toHomologyIso (n : ℤ)).inv ≫
        (HZ).map ((FZ).map (extendMap (fullCubeCechPullback g hg M U) embeddingUpNat)) := by
  let a := F.mapHomotopyEquiv ((E) U M)
  let b := F.mapHomotopyEquiv ((E) (fun i ↦ g ⁻¹ᵁ U i) ((PB g).obj M))
  rw [orderedCubeCechPullback, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.map_comp]
  change (a.toHomologyIso (n : ℤ)).inv ≫ _ ≫
      (b.toHomologyIso (n : ℤ)).hom ≫ (b.toHomologyIso (n : ℤ)).inv = _
  rw [Iso.hom_inv_id, Category.comp_id]

set_option maxHeartbeats 3000000 in
/-- Joint injectivity of actual geometric restrictions after scalar extension implies joint
injectivity for the map of bounded ordered Čech complexes used to compute the cone. -/
theorem mono_homologyMap_orderedCubeCechPair_of_full
    (h : Mono (HomologicalComplex.homologyMap
      (biprod.lift
        ((FN).map (fullCubeCechPullback g₁ hg₁ M U))
        ((FN).map (fullCubeCechPullback g₂ hg₂ M U))) n)) :
    Mono (HomologicalComplex.homologyMap
      ((FZ).map (biprod.lift (orderedCubeCechPullback U M g₁ hg₁)
        (orderedCubeCechPullback U M g₂ hg₂))) (n : ℤ)) := by
  let f₁ := fullCubeCechPullback g₁ hg₁ M U
  let f₂ := fullCubeCechPullback g₂ hg₂ M U
  let e := extendedCechHomologyIso F n
  have hn : Mono (biprod.lift ((FN ⋙ HN).map f₁) ((FN ⋙ HN).map f₂)) :=
    (mono_map_biprodLift_iff (HN) _ _).mp h
  have hz : Mono (biprod.lift ((HZ).map ((FZ).map
      (extendMap (fullCubeCechPullback g₁ hg₁ M U) embeddingUpNat)))
      ((HZ).map ((FZ).map (extendMap (fullCubeCechPullback g₂ hg₂ M U) embeddingUpNat)))) :=
    mono_biprodLift_of_commSquares _ _ _ _ (e.hom.app _) (e.hom.app _) (e.hom.app _)
      (e.hom.naturality f₁) (e.hom.naturality f₂) hn
  apply (mono_map_biprodLift_iff (FZ ⋙ HZ) _ _).mpr
  exact mono_biprodLift_of_commSquares _ _ _ _
    ((F.mapHomotopyEquiv ((E) U M)).toHomologyIso (n : ℤ)).inv
    ((F.mapHomotopyEquiv ((E) (fun i ↦ g₁ ⁻¹ᵁ U i) ((PB g₁).obj M))).toHomologyIso (n : ℤ)).inv
    ((F.mapHomotopyEquiv ((E) (fun i ↦ g₂ ⁻¹ᵁ U i) ((PB g₂).obj M))).toHomologyIso (n : ℤ)).inv
    (orderedCubeCechPullback_homology_square F n U M g₁ hg₁)
    (orderedCubeCechPullback_homology_square F n U M g₂ hg₂) hz

end Ordered

#print axioms extendedCechHomologyIso
#print axioms mono_homologyMap_orderedCubeCechPair_of_full

end
end GonalityDensity
