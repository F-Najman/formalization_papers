import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import DensityMordellLangUniformDivision
import TauCeti.AlgebraicGeometry.RationalPoint.FixedField
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Mathlib.FieldTheory.Galois.Basic

/-! # Galois invariants of the point group of an abelian variety -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable (A : AbelianVariety k)

local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of k)))
local notation "V" => Over.mk (Spec.algebraMap k L)
local notation "Points" => Additive (V ⟶ A.toOver)
local notation "Rational" => Additive (U ⟶ A.toOver)

private def galoisAutomorphismOver (σ : L ≃ₐ[k] L) : V ⟶ V :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom))
    (Spec.map_algHom_comp_map_algebraMap σ.toAlgHom)

private def precomposeSections {S T : Over (Spec (CommRingCat.of k))}
    (a : S ⟶ T) : (T ⟶ A.toOver) →* (S ⟶ A.toOver) where
  toFun p := a ≫ p
  map_one' := MonObj.comp_one a
  map_mul' p q := MonObj.comp_mul a p q

set_option backward.isDefEq.respectTransparency false in
/-- The Galois action on points is precomposition with the spectrum of the field automorphism. -/
def pointGroupGaloisRepresentation : Representation ℤ (L ≃ₐ[k] L) Points where
  toFun σ := (precomposeSections A (galoisAutomorphismOver σ)).toAdditive.toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    apply congrArg Additive.ofMul
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom ((1 : L ≃ₐ[k] L).toRingHom)) ≫ x.toMul.left = x.toMul.left
    rw [show CommRingCat.ofHom ((1 : L ≃ₐ[k] L).toRingHom) = 𝟙 _ from rfl, Spec.map_id,
      Category.id_comp]
  map_mul' σ τ := by
    apply LinearMap.ext
    intro x
    apply congrArg Additive.ofMul
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) ≫ x.toMul.left =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x.toMul.left)
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2

theorem pointGroupGaloisRepresentation_apply_left (σ : L ≃ₐ[k] L) (x : Points) :
    ((pointGroupGaloisRepresentation A σ x).toMul).left =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.toMul.left := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Rational points identify linearly with the invariant points over a finite Galois extension. -/
def rationalPointGroupEquivInvariants [FiniteDimensional k L] [IsGalois k L] :
    Rational ≃ₗ[ℤ] (pointGroupGaloisRepresentation (L := L) A).invariants := by
  let ρ := pointGroupGaloisRepresentation (L := L) A
  let a : V ⟶ U := toUnit V
  let f : Rational →ₗ[ℤ] Points := (precomposeSections A a).toAdditive.toIntLinearMap
  have hf (x : Rational) : f x ∈ ρ.invariants := by
    intro σ
    apply congrArg Additive.ofMul
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.algebraMap k L ≫ x.toMul.left =
      Spec.algebraMap k L ≫ x.toMul.left
    rw [← Category.assoc]
    have hσ : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.algebraMap k L =
        Spec.algebraMap k L := Spec.map_algHom_comp_map_algebraMap σ.toAlgHom
    rw [hσ]
  let g := f.codRestrict ρ.invariants hf
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    have h' := congrArg (fun z : ρ.invariants ↦ z.val.toMul.left) h
    change Spec.algebraMap k L ≫ x.toMul.left = Spec.algebraMap k L ≫ y.toMul.left at h'
    apply congrArg Additive.ofMul
    exact Over.OverMorphism.ext ((cancel_epi (Spec.algebraMap k L)).mp h')
  · intro y
    let S : Set (L →+* L) := Set.range fun σ : L ≃ₐ[k] L ↦ σ.toRingHom
    have hS : Set.range (Algebra.ofId k L) = {b | ∀ σ ∈ S, σ b = b} := by
      ext b
      change b ∈ Set.range (algebraMap k L) ↔ ∀ σ ∈ S, σ b = b
      rw [IsGalois.mem_range_algebraMap_iff_fixed]
      constructor
      · rintro h _ ⟨σ, rfl⟩
        exact h σ
      · intro h σ
        exact h σ.toRingHom (Set.mem_range_self σ)
    let e := AlgHom.fromSpecOverEquivOfRangeEq (Algebra.ofId k L) S hS A.toOver.hom
    let p : {x : Spec (CommRingCat.of L) ⟶ A.toOver.left //
        x ≫ A.toOver.hom = Spec.algebraMap k L ∧
        ∀ σ ∈ S, Spec.map (CommRingCat.ofHom σ) ≫ x = x} :=
      ⟨y.val.toMul.left, Over.w y.val.toMul, by
        rintro _ ⟨σ, rfl⟩
        exact congrArg (fun z : Points ↦ z.toMul.left) (y.property σ)⟩
    let x : U ⟶ A.toOver := Over.homMk (e.symm p).val (by
      have h := (e.symm p).property
      change (e.symm p).val ≫ A.toOver.hom = 𝟙 _
      simpa only [show CommRingCat.ofHom (algebraMap k k) = 𝟙 _ from rfl, Spec.map_id] using h)
    refine ⟨Additive.ofMul x, Subtype.ext (congrArg Additive.ofMul (Over.OverMorphism.ext ?_))⟩
    change Spec.algebraMap k L ≫ (e.symm p).val = p.val
    exact AlgHom.SpecMap_comp_fromSpecOverEquivOfRangeEq_symm_apply
      (Algebra.ofId k L) S hS A.toOver.hom p

theorem rationalPointGroupEquivInvariants_apply_val [FiniteDimensional k L] [IsGalois k L]
    (x : Rational) :
    (rationalPointGroupEquivInvariants (L := L) A x).val.toMul = toUnit V ≫ x.toMul := rfl

#print axioms pointGroupGaloisRepresentation
#print axioms rationalPointGroupEquivInvariants

end
end GonalityDensity
