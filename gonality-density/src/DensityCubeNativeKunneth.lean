import DensityCubeCechFaceCoboundary
import DensityCubeProductCech
import DensityCubeCocycleInjectivity
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-! # Two-face injectivity for the ordinary Čech complexes of the structure sheaves -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open AlgebraicGeometry.Cube AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1550000

variable {k : Type u} [Field k] {X Y Q : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Q.Over (Spec (.of k))]

variable [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] [GeometricallyIntegral (Y ↘ Spec (.of k))]
    {pX : Q ⟶ X} {pY : Q ⟶ Y}
    (H : IsPullback pX pY (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    (x : Spec (.of k) ⟶ X) (hx : x ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (y : Spec (.of k) ⟶ Y) (hy : y ≫ (Y ↘ Spec (.of k)) = 𝟙 _)
    (hQ : Q ↘ Spec (.of k) = pX ≫ (X ↘ Spec (.of k)))

local notation "f" => (X ↘ Spec (.of k))
local notation "g" => (Y ↘ Spec (.of k))

local notation "FX" => faceX H y hy
local notation "FY" => faceY H x hx

omit [IsProper f] [IsProper g] [GeometricallyIntegral f] [GeometricallyIntegral g] in
include hQ in
private theorem faceX_over : (FX) ≫ (Q ↘ Spec (.of k)) = f :=
  (congrArg ((FX) ≫ ·) hQ).trans (faceX_pr H y hy)

omit [IsProper f] [IsProper g] [GeometricallyIntegral f] [GeometricallyIntegral g] in
include hQ in
private theorem faceY_over : (FY) ≫ (Q ↘ Spec (.of k)) = g :=
  (congrArg ((FY) ≫ ·) hQ).trans (faceY_pr H x hx)

variable {I J : Type u} [Finite I] [Finite J]
    (U : I → X.Opens) (V : J → Y.Opens) (hUa : ∀ a, IsAffineOpen (U a)) (hVa : ∀ b, IsAffineOpen (V b))
    (hU : (⊤ : X.Opens) = ⨆ a, U a) (hV : (⊤ : Y.Opens) = ⨆ b, V b)
    (a₀ : I) (hxa : Set.range x ⊆ U a₀) (b₀ : J) (hyb : Set.range y ⊆ V b₀)

local notation "B" => W pX pY U V
local notation "P" => (sectionsBasePresheafFunctor k).obj (𝟙_ Q.Modules)
local notation "PX" => (sectionsBasePresheafFunctor k).obj (𝟙_ X.Modules)
local notation "PY" => (sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)
local notation "C" => (cechComplexFunctor (B)).obj (P)
local notation "DX" => (cechComplexFunctor (fun w ↦ (FX) ⁻¹ᵁ (B) w)).obj (PX)
local notation "DY" => (cechComplexFunctor (fun w ↦ (FY) ⁻¹ᵁ (B) w)).obj (PY)

include H hUa hVa hU hV hxa hyb in
/-- If an ordinary Čech cocycle on the product restricts to a coboundary on each face, it is
itself a coboundary. Here both maps are the native cochain maps of actual scheme morphisms. -/
theorem exists_native_productCech_coboundary_of_faceCoboundaries
    (c : (C).X 1) (hc : ((C).d 1 2).hom c = 0)
    (sX : (DX).X 0) (sY : (DY).X 0)
    (hsX : ((DX).d 0 1).hom sX =
      ((fullCubeUnitCechPullback (FX) (faceX_over H y hy hQ) (B)).f 1).hom c)
    (hsY : ((DY).d 0 1).hom sY =
      ((fullCubeUnitCechPullback (FY) (faceY_over H x hx hQ) (B)).f 1).hom c) :
    ∃ s : (C).X 0, ((C).d 0 1).hom s = c := by
  have hfX (a : I) : U a ≤ (FX) ⁻¹ᵁ (B) (a, b₀) := le_faceX_preimage H y hy hyb
  have hfY (b : J) : V b ≤ (FY) ⁻¹ᵁ (B) (a₀, b) := le_faceY_preimage H x hx hxa
  let a (z z' : I × J) : Γ(Q, (B) z ⊓ (B) z') := cechOneComponent (B) (P) c z z'
  have ha := cechOneComponent_cocycle (B) (P) c hc
  obtain ⟨t, ht⟩ := exists_coboundary_of_faces H x hx y hy U V hUa hVa hU hV
    a₀ hxa b₀ hyb a ha
    (exists_openFamily_coboundary_of_fullCubeUnitCechPullback (FX) (faceX_over H y hy hQ) (B) U
      (fun a ↦ (a, b₀)) hfX c sX hsX)
    (exists_openFamily_coboundary_of_fullCubeUnitCechPullback (FY) (faceY_over H x hx hQ) (B) V
      (fun b ↦ (a₀, b)) hfY c sY hsY)
  let s := cechZeroOfFamily (B) (P) t
  refine ⟨s, cechOneComponent_ext (B) (P) _ _ fun z z' ↦ ?_⟩
  rw [cechOneComponent_d]
  change ((P).map (homOfLE (inf_le_right : (B) z ⊓ (B) z' ≤ (B) z')).op).hom
      (cechZeroComponent (B) (P) (cechZeroOfFamily (B) (P) t) z') -
    ((P).map (homOfLE (inf_le_left : (B) z ⊓ (B) z' ≤ (B) z)).op).hom
      (cechZeroComponent (B) (P) (cechZeroOfFamily (B) (P) t) z) = a z z'
  rw [cechZeroComponent_ofFamily, cechZeroComponent_ofFamily]
  exact (ht z z').symm

include H hUa hVa hU hV hxa hyb in
/-- The map from the ordinary Čech cohomology of a proper geometrically integral product to
the two rational faces is injective in degree one. -/
theorem mono_homologyMap_productFaceCechUnit :
    Mono (HomologicalComplex.homologyMap
      (biprod.lift
        (fullCubeUnitCechPullback (FX) (faceX_over H y hy hQ) (B))
        (fullCubeUnitCechPullback (FY) (faceY_over H x hx hQ) (B))) 1) :=
  mono_homologyMap_biprodLift_one_of_coboundary _ _ fun c hc ⟨sX, hsX⟩ ⟨sY, hsY⟩ ↦
    exists_native_productCech_coboundary_of_faceCoboundaries H x hx y hy hQ U V hUa hVa hU hV
      a₀ hxa b₀ hyb c hc sX sY hsX hsY

#print axioms exists_native_productCech_coboundary_of_faceCoboundaries
#print axioms mono_homologyMap_productFaceCechUnit

end
end GonalityDensity
