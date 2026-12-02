import DensityMordellLangPointedRationalSection
import DensityMordellLangRapidTuples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry TopologicalSpace
open MvPolynomial Finset

set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 500000

namespace GonalityDensity
universe u

variable {k σ : Type u} [Field k] [NumberField k] [Fintype σ] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => MvPolynomial.homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over S)

private theorem exists_product_factorization {C : Type u} [Category C] [HasFiniteProducts C]
    {n : ℕ} (X Y : Fin n → C) (A : C) (p : A ⟶ ∏ᶜ X)
    (j : ∀ a, Y a ⟶ X a) (l : ∀ a, A ⟶ Y a)
    (h : ∀ a, l a ≫ j a = p ≫ Pi.π X a) :
    ∃ q : A ⟶ ∏ᶜ Y, q ≫ Limits.Pi.map j = p ∧ ∀ a, q ≫ Pi.π Y a = l a := by
  let q : A ⟶ ∏ᶜ Y := Limits.Pi.lift l
  have hq (a : Fin n) : q ≫ Pi.π Y a = l a := Limits.Pi.lift_comp_π l a
  refine ⟨q, ?_, hq⟩
  apply Pi.hom_ext
  intro a
  rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, hq a, h a]

private theorem exists_overSection_changeSource {C : Type u} [Category C] {Z : C}
    (f : Z ⟶ Z) (hf : f = 𝟙 Z) {Y : Over Z} (q : Over.mk (𝟙 Z) ⟶ Y) :
    ∃ q₀ : Over.mk f ⟶ Y, q₀.left = q.left :=
  ⟨Over.homMk q.left ((Over.w q).trans hf.symm), rfl⟩

private theorem groundFieldSpecMap_id (k : Type u) [Field k] :
    Spec.algebraMap k k = 𝟙 (Spec (CommRingCat.of k)) := by
  simp only [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- The descended factors meet the same fixed source open, including after
any sequence of proper cuts through the components of the original tuple. -/
theorem exists_pointed_subproduct_section
    {idx : Fin (N+1) ≃ σ} {X : Over S} {i : X.left ⟶ Proj G} {n : ℕ}
    (p : U ⟶ ∏ᶜ (fun _ : Fin n ↦ X))
    (v : ∀ a : Fin n, PointedProjectiveFactor idx X i ((p ≫ Pi.π (fun _ : Fin n ↦ X) a).left)) :
    let Y (a : Fin n) := (v a).Y
    let j (a : Fin n) := (v a).incl
    ∃ (q : U ⟶ ∏ᶜ Y) (q₀ : Over.mk (Spec.algebraMap k k) ⟶ ∏ᶜ Y),
      q ≫ Limits.Pi.map j = p ∧ q₀.left = q.left ∧
      (∀ a, (q ≫ Pi.π Y a).left = (v a).y) ∧
      (Limits.Pi.map j).left (rationalSectionValue q) = rationalSectionValue p := by
  intro Y j
  let x (a : Fin n) : U ⟶ X := p ≫ Pi.π (fun _ : Fin n ↦ X) a
  let l (a : Fin n) : U ⟶ Y a := pointedFactorRationalSection (x a) (v a)
  have hl (a : Fin n) : l a ≫ j a = x a := pointedFactorRationalSection_comp (x a) (v a)
  obtain ⟨q, hq, hp⟩ := exists_product_factorization (fun _ : Fin n ↦ X) Y U p j l hl
  obtain ⟨q₀, hq₀⟩ := exists_overSection_changeSource (Spec.algebraMap k k) (groundFieldSpecMap_id k) q
  refine ⟨q, q₀, hq, hq₀, ?_, ?_⟩
  · intro a
    exact congrArg Over.Hom.left (hp a)
  · exact congrArg (fun t : U ⟶ ∏ᶜ (fun _ : Fin n ↦ X) => rationalSectionValue t) hq


end GonalityDensity

#print axioms GonalityDensity.exists_pointed_subproduct_section
