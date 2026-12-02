import TauCeti.AlgebraicGeometry.RationalPoint.Geometric
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Mathlib.GroupTheory.Finiteness

/-!
# A common finite field for lifting rational points

A point of a quasi-finite scheme descends to the finite field which is the
image of its residue field. The lifts of finitely many generators of a
rational point group may therefore all be taken over a common finite field.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A geometric point of a scheme quasi-finite over a field factors through
the spectrum of a finite extension in its field of values. -/
theorem exists_point_over_finite_intermediateField
    {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyQuasiFinite f]
    (t : Spec (CommRingCat.of Ω) ⟶ X) (ht : t ≫ f = Spec.algebraMap k Ω) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧
      ∃ s : Spec (CommRingCat.of L) ⟶ X,
        s ≫ f = Spec.algebraMap k L ∧ Spec.algebraMap L Ω ≫ s = t := by
  obtain ⟨⟨y, φ⟩, rfl⟩ := (X.SpecToEquivOfField Ω).symm.surjective t
  simp only [Scheme.SpecToEquivOfField_symm_apply] at ht ⊢
  have := (f y).isPrime
  let ψ : k →+* (Spec (CommRingCat.of k)).residueField (f y) :=
    (Scheme.Spec.residueFieldIso (CommRingCat.of k) (f y)).inv.hom.comp
      (algebraMap k (f y).asIdeal.ResidueField)
  have hψ : Function.Surjective ψ := by
    rw [RingHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso
      (Scheme.Spec.residueFieldIso (CommRingCat.of k) (f y)).inv).surjective.comp
        (f y).asIdeal.algebraMap_residueField_surjective
  have h : CommRingCat.ofHom (algebraMap k (f y).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (CommRingCat.of k) (f y)).inv ≫ f.residueFieldMap y ≫ φ =
        CommRingCat.ofHom (algebraMap k Ω) := by
    apply Spec.map_injective
    change (Spec.map φ ≫ X.fromSpecResidueField y) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) at ht
    rw [← ht]
    simp only [Spec.map_comp, Category.assoc]
    rw [Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hφ (c : k) : φ ((f.residueFieldMap y) (ψ c)) = algebraMap k Ω c := by
    simpa only [ψ, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using congr($h c)
  algebraize [ψ, (f.residueFieldMap y).hom, (f.residueFieldMap y).hom.comp ψ]
  have hFin1 : Module.Finite k ((Spec (CommRingCat.of k)).residueField (f y)) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) hψ
  have hFin2 : Module.Finite k (X.residueField y) :=
    Module.Finite.trans ((Spec (CommRingCat.of k)).residueField (f y)) _
  let φ' : X.residueField y →ₐ[k] Ω := { φ.hom with commutes' := hφ }
  let L := φ'.fieldRange
  let γ : X.residueField y →ₐ[k] L := φ'.equivFieldRange.toAlgHom
  let s := Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ X.fromSpecResidueField y
  have hComp : Spec.algebraMap L Ω ≫ s = Spec.map φ ≫ X.fromSpecResidueField y := by
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
  refine ⟨L, φ'.equivFieldRange.toLinearEquiv.finiteDimensional, s, ?_, hComp⟩
  have hEpi : Epi (Spec.algebraMap L Ω) := Flat.epi_of_flat_of_surjective _
  apply (cancel_epi (Spec.algebraMap L Ω)).mp
  rw [← Category.assoc, hComp, ht, Spec.algebraMap_comp_algebraMap]

set_option backward.isDefEq.respectTransparency false in
/-- A finite family of geometric points of a quasi-finite scheme over
a field has one common finite field of definition. -/
theorem exists_common_finite_field_of_finite_family
    {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyQuasiFinite f] {I : Type*} [Finite I]
    (t : I → (Spec (CommRingCat.of Ω) ⟶ X))
    (ht : ∀ i, t i ≫ f = Spec.algebraMap k Ω) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧
      ∃ s : I → (Spec (CommRingCat.of L) ⟶ X),
        ∀ i, s i ≫ f = Spec.algebraMap k L ∧ Spec.algebraMap L Ω ≫ s i = t i := by
  choose F hF p hOver hLift using fun i => exists_point_over_finite_intermediateField f (t i) (ht i)
  let L : IntermediateField k Ω := ⨆ i : I, F i
  have hL : FiniteDimensional k L := IntermediateField.finiteDimensional_iSup_of_finite (t := F)
  let e (i : I) : F i →ₐ[k] L := IntermediateField.inclusion (le_iSup F i)
  let j (i : I) : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (F i)) :=
    Spec.map (CommRingCat.ofHom (e i).toRingHom)
  refine ⟨L, hL, fun i => j i ≫ p i, fun i => ⟨?_, ?_⟩⟩
  · rw [Category.assoc, hOver]
    exact Spec.map_algHom_comp_map_algebraMap (e i)
  · rw [← Category.assoc, ← hLift i]
    congr 1
    rw [← Spec.map_comp]
    rfl

section Group

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

private abbrev pointDomain (L : Type u) [Field L] [Algebra k L] : Over B :=
  Over.mk (Spec.algebraMap k L)

set_option backward.isDefEq.respectTransparency false in
theorem exists_finite_field_lift_of_rational_point
    {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {X Y : Over B} (f : X ⟶ Y) [LocallyQuasiFinite f.left] [Surjective f.left]
    (s : U ⟶ Y) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧
      ∃ t : pointDomain (k := k) L ⟶ X, t ≫ f = toUnit _ ≫ s := by
  let P := pullback f.left s.left
  let g : P ⟶ B := pullback.snd f.left s.left
  have hLoc : LocallyQuasiFinite g := inferInstanceAs (LocallyQuasiFinite (pullback.snd f.left s.left))
  have hSurj : Surjective g := inferInstanceAs (Surjective (pullback.snd f.left s.left))
  obtain ⟨x, _⟩ := g.surjective (IsLocalRing.closedPoint k)
  obtain ⟨t, ht, _⟩ := g.exists_comp_eq_and_apply_eq_of_isAlgClosed (Ω := Ω) x
  obtain ⟨L, hL, z, hz, _⟩ := exists_point_over_finite_intermediateField g t ht
  have hFibre : pullback.fst f.left s.left ≫ X.hom = g := by
    rw [← Over.w f, ← Category.assoc, pullback.condition, Category.assoc, Over.w s]
    exact Category.comp_id _
  let y : pointDomain (k := k) L ⟶ X :=
    Over.homMk (z ≫ pullback.fst f.left s.left) (by rw [Category.assoc, hFibre]; exact hz)
  refine ⟨L, hL, y, Over.OverMorphism.ext ?_⟩
  change (z ≫ pullback.fst f.left s.left) ≫ f.left = Spec.algebraMap k L ≫ s.left
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ s.left) hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A surjective quasi-finite homomorphism lifts a finitely generated
ground-field point group over one finite extension. -/
theorem exists_common_finite_lifting_field
    {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {X Y : Over B} [GrpObj X] [GrpObj Y] (f : X ⟶ Y) [IsMonHom f]
    [LocallyQuasiFinite f.left] [Surjective f.left] [Group.FG (U ⟶ Y)] :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧
      ∀ s : U ⟶ Y, ∃ t : pointDomain (k := k) L ⟶ X, t ≫ f = toUnit _ ≫ s := by
  obtain ⟨S, hGen, hS⟩ := (Group.fg_iff (G := (U ⟶ Y))).mp inferInstance
  choose F hF r hr using fun s : S => exists_finite_field_lift_of_rational_point (Ω := Ω) f s.val
  let L : IntermediateField k Ω := ⨆ s : S, F s
  have hF' : ∀ s : S, FiniteDimensional k (F s) := hF
  have hS' : Finite S := hS.to_subtype
  have hL : FiniteDimensional k L := IntermediateField.finiteDimensional_iSup_of_finite (t := F)
  let T := pointDomain (k := k) L
  let post : (T ⟶ X) →* (T ⟶ Y) :=
    { toFun := fun t => t ≫ f, map_one' := MonObj.one_comp f, map_mul' := fun _ _ => MonObj.mul_comp _ _ f }
  let pre : (U ⟶ Y) →* (T ⟶ Y) :=
    { toFun := fun s => toUnit T ≫ s, map_one' := MonObj.comp_one _, map_mul' := fun _ _ => MonObj.comp_mul _ _ _ }
  let H : Subgroup (U ⟶ Y) := post.range.comap pre
  have hH : S ⊆ H := by
    intro s hs
    let e : (F ⟨s, hs⟩) →ₐ[k] L := IntermediateField.inclusion (le_iSup F ⟨s, hs⟩)
    let j : T ⟶ pointDomain (k := k) (F ⟨s, hs⟩) :=
      Over.homMk (Spec.map (CommRingCat.ofHom e.toRingHom))
        (Spec.map_algHom_comp_map_algebraMap e)
    refine ⟨j ≫ r ⟨s, hs⟩, ?_⟩
    change (j ≫ r ⟨s, hs⟩) ≫ f = toUnit T ≫ s
    rw [Category.assoc, hr, ← Category.assoc, toUnit_unique (j ≫ toUnit _) (toUnit T)]
  have hTop : (⊤ : Subgroup (U ⟶ Y)) ≤ H := hGen ▸ (Subgroup.closure_le H).mpr hH
  refine ⟨L, hL, fun s => ?_⟩
  have hs : s ∈ H := hTop (show s ∈ (⊤ : Subgroup (U ⟶ Y)) from trivial)
  exact hs

end Group

end
end GonalityDensity

#print axioms GonalityDensity.exists_point_over_finite_intermediateField
#print axioms GonalityDensity.exists_common_finite_field_of_finite_family

#print axioms GonalityDensity.exists_finite_field_lift_of_rational_point
#print axioms GonalityDensity.exists_common_finite_lifting_field
