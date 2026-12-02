import DensityMordellLangWeightedDifference
import DensityMordellLangGeometricFiniteFibre
import DensityMordellLangIntegralProducts
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Base change of weighted differences

The weighted adjacent-difference construction commutes with field
base change through the canonical finite-product isomorphisms.
-/

open CategoryTheory Limits AlgebraicGeometry Set
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] (J : AbelianVariety k)

local notation "B" => Spec (CommRingCat.of k)
local notation "E" => Spec (CommRingCat.of L)
local notation "g" => Spec.algebraMap k L
local notation "F" => Over.pullback (Spec.algebraMap k L)
local notation "G" => J.toOver
local notation "GeoGroup" => AbelianVariety.toOver (AbelianVariety.baseChange J L)

set_option backward.isDefEq.respectTransparency false in
/-- Base change is a homomorphism on each group of morphisms into
the abelian variety. -/
def abelianPullbackMorphismMulHom (X : Over B) :
    (X ⟶ G) →* ((F).obj X ⟶ GeoGroup) := by
  let e : ((F).obj X ⟶ GeoGroup) ≃* ((Over.map g).obj ((F).obj X) ⟶ G) :=
    GroupScheme.baseChangePointMulEquiv g (Grp.mk G) ((F).obj X)
  let c := (Over.mapPullbackAdj g).counit.app X
  have hc (s : X ⟶ G) : e ((F).map s) = c ≫ s := by
    let adj := Over.mapPullbackAdj g
    calc
      e ((F).map s) = (adj.homEquiv ((F).obj X) G).symm (𝟙 _ ≫ (F).map s) := by
        rw [Category.id_comp]
        rfl
      _ = (adj.homEquiv ((F).obj X) X).symm (𝟙 _) ≫ s :=
        adj.homEquiv_naturality_right_symm (𝟙 _) s
      _ = c ≫ s := by
        rw [Adjunction.homEquiv_counit, (Over.map g).map_id ((F).obj X), Category.id_comp]
  refine { toFun := fun s => (F).map s, map_one' := ?_, map_mul' := fun s t => ?_ }
  · apply e.injective
    rw [hc, map_one, MonObj.comp_one]
  · apply e.injective
    rw [hc, map_mul, hc, hc, MonObj.comp_mul]

@[simp]
theorem abelianPullbackMorphismMulHom_apply (X : Over B) (s : X ⟶ G) :
    abelianPullbackMorphismMulHom (L := L) J X s = (F).map s := rfl

private theorem weighted_projection {n : ℕ} {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (i : Fin n) :
    weightedAbelianDifference e w ≫ Pi.π (fun _ : Fin n => G) i =
      (Pi.π X i.succ ≫ e i.succ) ^ w i.succ /
        (Pi.π X i.castSucc ≫ e i.castSucc) ^ w i.castSucc := by
  simp only [weightedAbelianDifference, variedAbelianDifference, Pi.lift_comp_π,
    MonObj.comp_pow, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The base change of an actual weighted difference equals the
weighted difference of the base-changed factors and group law. -/
theorem weightedAbelianDifference_baseChange {n : ℕ} {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) :
    (F).map (weightedAbelianDifference e w) ≫
      (PreservesProduct.iso F (fun _ : Fin n => G)).hom =
    (PreservesProduct.iso F X).hom ≫
      weightedAbelianDifference (J := J.baseChange L) (fun i => (F).map (e i)) w := by
  apply Pi.hom_ext
  intro i
  let e' (i : Fin (n + 1)) : (F).obj (X i) ⟶ GeoGroup := (F).map (e i)
  let c := (PreservesProduct.iso F X).hom
  have hProj (j : Fin (n + 1)) :
      c ≫ Pi.π (fun t => (F).obj (X t)) j = (F).map (Pi.π X j) := by
    simp [c]
  have hmap : (F).map (weightedAbelianDifference e w) ≫
      (PreservesProduct.iso F (fun _ : Fin n => G)).hom ≫ Pi.π _ i =
      (F).map (weightedAbelianDifference e w ≫ Pi.π _ i) := by
    rw [PreservesProduct.iso_hom, piComparison_comp_π, Functor.map_comp]
  rw [Category.assoc, Category.assoc, hmap, weighted_projection]
  change _ = c ≫ weightedAbelianDifference e' w ≫ Pi.π (fun _ : Fin n => GeoGroup) i
  rw [weighted_projection (J.baseChange L)]
  let φ := abelianPullbackMorphismMulHom (L := L) J (∏ᶜ X)
  change φ ((Pi.π X i.succ ≫ e i.succ) ^ w i.succ /
    (Pi.π X i.castSucc ≫ e i.castSucc) ^ w i.castSucc) = _
  rw [map_div, map_pow, map_pow, GrpObj.comp_div, MonObj.comp_pow, MonObj.comp_pow]
  simp only [φ, abelianPullbackMorphismMulHom_apply, Functor.map_comp, e', ← Category.assoc, hProj]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical base-change square of a morphism in the over
category is cartesian as a square of schemes. -/
theorem isPullback_over_pullback_map {X Y : Over B} (f : X ⟶ Y) :
    IsPullback ((F).map f).left (pullback.fst X.hom g)
      (pullback.fst Y.hom g) f.left := by
  have hR := (IsPullback.of_hasPullback Y.hom g).flip
  have hSecond : ((F).map f).left ≫ pullback.snd Y.hom g = pullback.snd X.hom g :=
    ((F).map f).w
  have hBig : IsPullback (((F).map f).left ≫ pullback.snd Y.hom g)
      (pullback.fst X.hom g) g (f.left ≫ Y.hom) := by
    rw [hSecond, f.w]
    exact (IsPullback.of_hasPullback X.hom g).flip
  refine IsPullback.of_right hBig ?_ hR
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The weighted difference map on the original ground-field models
is finite and surjective over a nonempty open of its image, using
the finite-stabilizer conditions on the geometric factors. -/
theorem exists_finite_open_groundField_weightedAbelianDifference [IsAlgClosed L]
    {n : ℕ} {X : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G)
    [∀ i, IsClosedImmersion (e i).left]
    (w : Fin (n + 1) → ℕ) (hw : ∀ i, IsUnit (w i : L))
    (x₀ : 𝟙_ (Over E) ⟶ (F).obj (X 0))
    (hDim : topologicalKrullDim ((F).obj (X 0)).left ≤ (n : WithBot ℕ∞))
    (hIrr : ∀ i : Fin n, IsIrreducible (Set.range ((F).map (e i.succ)).left))
    (hStab : ∀ i : Fin n, (translationStabilizerLocus (J.baseChange L)
      (Set.range ((F).map (e i.succ)).left)).Finite) :
    let d := (weightedAbelianDifference e w).left
    ∃ V : d.image.Opens, (V : Set d.image).Nonempty ∧
      IsFinite (d.toImage ∣_ V) ∧ Surjective (d.toImage ∣_ V) := by
  let eL (i : Fin (n + 1)) : (F).obj (X i) ⟶ GeoGroup := (F).map (e i)
  have hClosed (i) : IsClosedImmersion (eL i).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_over_pullback_map (L := L) (e i)).flip inferInstance
  obtain ⟨s, hs⟩ := exists_finite_fibre_weightedAbelianDifference eL w hw x₀ hDim hIrr hStab
  let d := weightedAbelianDifference e w
  let dL := weightedAbelianDifference eL w
  let a := PreservesProduct.iso F X
  let b := PreservesProduct.iso F (fun _ : Fin n => G)
  let zL := evaluateSection s
  let z := a.inv.left zL
  have hz : a.hom.left z = zL := by
    change a.hom.left (a.inv.left zL) = _
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]
    rfl
  have hComp : (F).map d ≫ b.hom = a.hom ≫ dL :=
    weightedAbelianDifference_baseChange (L := L) J e w
  have he (t : ((F).obj (∏ᶜ X)).left) :
      b.hom.left (((F).map d).left t) = dL.left (a.hom.left t) :=
    congrArg (fun m => m.left t) hComp
  have hFinL : (dL.left ⁻¹' {dL.left zL}).Finite :=
    finite_preimage_singleton_of_finite_section_fibre dL s hs
  have hIso : IsIso a.hom.left := inferInstanceAs (IsIso ((Over.forget E).map a.hom))
  have hFin : (((F).map d).left ⁻¹' {((F).map d).left z}).Finite := by
    refine (hFinL.preimage a.hom.left.homeomorph.injective.injOn).subset fun t ht => ?_
    change ((F).map d).left t = ((F).map d).left z at ht
    change dL.left (a.hom.left t) = dL.left zL
    rw [← he, ht, he, hz]
  have hProper : IsProper d.left := isProper_variedAbelianDifference_of_proper_factors _
    (fun i => by rw [← Over.w (e i)]; infer_instance)
  exact exists_finite_open_toImage_of_finite_cartesian_fibre
    (isPullback_over_pullback_map (L := L) d).flip z hFin

set_option backward.isDefEq.respectTransparency false in
/-- For each fixed tuple of weights the geometric finite-fibre argument
gives a projective height comparison on a dense open over the ground
number field. -/
theorem exists_projectiveHeightAlong_le_groundField_weightedAbelianDifference
    [NumberField k] [IsAlgClosed L] {n : ℕ} {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) [∀ i, IsClosedImmersion (e i).left]
    (hIntegral : ∀ i, GeometricallyIntegral (X i).hom)
    (w : Fin (n + 1) → ℕ) (hw : ∀ i, IsUnit (w i : L))
    (x₀ : 𝟙_ (Over E) ⟶ (F).obj (X 0))
    (hDim : topologicalKrullDim ((F).obj (X 0)).left ≤ (n : WithBot ℕ∞))
    (hIrr : ∀ i : Fin n, IsIrreducible (Set.range ((F).map (e i.succ)).left))
    (hStab : ∀ i : Fin n, (translationStabilizerLocus (J.baseChange L)
      (Set.range ((F).map (e i.succ)).left)).Finite)
    {ν ξ : Type u} [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
    (y₀ : (weightedAbelianDifference e w).left.image ⟶ B)
    (eX : (∏ᶜ X).left ⟶ Proj (homogeneousSubmodule k (ξ → k)))
    (heX : eX ≫ projToSpec k (ξ → k) = (weightedAbelianDifference e w).left.toImage ≫ y₀)
    (eY : (weightedAbelianDifference e w).left.image ⟶
      Proj (homogeneousSubmodule k (ν → k))) [IsClosedImmersion eY]
    (heY : eY ≫ projToSpec k (ν → k) = y₀) :
    let f := (weightedAbelianDifference e w).left.toImage
    ∃ (W : (weightedAbelianDifference e w).left.image.Opens) (C D : ℝ),
      Dense (W : Set (weightedAbelianDifference e w).left.image) ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ p : FieldSection (f ≫ y₀), f (p.val (IsLocalRing.closedPoint k)) ∈ W →
      projectiveHeightAlong eX heX p ≤ C + D *
        projectiveHeightAlong eY heY ⟨p.val ≫ f, by rw [Category.assoc, p.property]⟩ := by
  have hProduct := geometricallyIntegral_finite_product_of_field X hIntegral (fun i => by
    rw [← Over.w (e i), LocallyOfFinitePresentation.iff_locallyOfFiniteType]
    infer_instance)
  have hSource : IsIntegral (∏ᶜ X).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (∏ᶜ X).hom
  have hProper : IsProper (weightedAbelianDifference e w).left :=
    isProper_variedAbelianDifference_of_proper_factors _
      (fun i => by rw [← Over.w (e i)]; infer_instance)
  obtain ⟨V, hV, hFinite, _⟩ :=
    exists_finite_open_groundField_weightedAbelianDifference J e w hw x₀ hDim hIrr hStab
  obtain ⟨W, C, D, hW, _, hC, hD, hCompare⟩ :=
    exists_projectiveHeightAlong_le_of_finite_on_open
      (weightedAbelianDifference e w).left.toImage V hV y₀ eX heX eY heY
  exact ⟨W, C, D, hW, hC, hD, hCompare⟩

end
end GonalityDensity

#print axioms GonalityDensity.abelianPullbackMorphismMulHom
#print axioms GonalityDensity.weightedAbelianDifference_baseChange
#print axioms GonalityDensity.isPullback_over_pullback_map
#print axioms GonalityDensity.exists_finite_open_groundField_weightedAbelianDifference
#print axioms GonalityDensity.exists_projectiveHeightAlong_le_groundField_weightedAbelianDifference
