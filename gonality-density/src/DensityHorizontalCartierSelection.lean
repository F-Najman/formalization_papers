import DensityDescendedFrobeniusProperness
import DensityHorizontalScheme
import DensityHorizontalCommonRank
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial

/-!
# The prime horizontal Cartier divisor in the original product

A horizontal component of the finite divisor has codimension one in the
smooth ambient relative curve. Its reduced scheme structure is Cartier when
the ambient local rings are factorial. The subsequent base change preserves
its rank bound and the dominance of every geometric component.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Order
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace GonalityDensity

universe u

noncomputable section

set_option maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false in
/-- An integral closed subscheme finite and dominant over the parameter of
a smooth relative curve is an effective Cartier divisor in a locally factorial ambient. -/
theorem isEffectiveCartier_ker_of_integral_finite_dominant
    {X A Z : Scheme.{u}} [IsIntegral X] [IsIntegral A] [IsNoetherian X]
    [IsLocallyNoetherian A] [IsIntegral Z]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (q : X ⟶ A) [SmoothOfRelativeDimension 1 q] (i : Z ⟶ X)
    [IsClosedImmersion i] [IsFinite (i ≫ q)] [IsDominant (i ≫ q)] :
    i.ker.IsEffectiveCartier := by
  let I := i.ker
  let E : Z ≅ I.subscheme := asIso i.toImage
  have hE : E.hom ≫ I.subschemeι = i := i.toImage_imageι
  have hEq : E.hom ≫ I.subschemeι ≫ q = i ≫ q := by rw [← Category.assoc, hE]
  have : IsIntegral I.subscheme := IsIntegral.of_isIso E.hom
  have : IsFinite (E.hom ≫ I.subschemeι ≫ q) := hEq ▸ inferInstanceAs (IsFinite (i ≫ q))
  have : IsFinite (I.subschemeι ≫ q) :=
    (MorphismProperty.cancel_left_of_respectsIso @IsFinite E.hom _).mp inferInstance
  have : IsDominant (E.hom ≫ I.subschemeι ≫ q) := hEq ▸ inferInstanceAs (IsDominant (i ≫ q))
  have : IsDominant (I.subschemeι ≫ q) := IsDominant.of_comp E.hom _
  let z := genericPoint I.subscheme
  let η := I.subschemeι z
  have hy : q η = genericPoint A :=
    isDominant_iff_genericPoint_eq.mp (inferInstance : IsDominant (I.subschemeι ≫ q))
  have h0 : coheight (q η) = 0 := by
    rw [hy, coheight_eq_zero, Scheme.isMax_iff_eq_genericPoint]
  have hF : IsClosed ({q.asFiber η} : Set (q.fiber (q η))) :=
    isClosed_asFiber_of_finite_subscheme q I z
  have hdimF : SmoothOfRelativeDimension 1 (q.fiberToSpecResidueField (q η)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd q (A.fromSpecResidueField (q η))))
  have h1 := coheight_eq_of_isClosed_of_smoothOfRelativeDimension
    (q.fiberToSpecResidueField (q η)) (n := 1) hF
  let e := q.fiberHomeo (q η)
  let e' : q.fiber (q η) ≃o q ⁻¹' {q η} :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {u v} ↦ (q.fiberι (q η)).isEmbedding.isInducing.specializes_iff }
  have hpre : e' (q.asFiber η) = (⟨η, rfl⟩ : q ⁻¹' {q η}) := e.apply_symm_apply _
  have hpre' : coheight (⟨η, rfl⟩ : q ⁻¹' {q η}) = 1 := by
    rw [← hpre, coheight_orderIso e']
    exact h1
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : Flat q := inferInstance
  have hη : coheight η = 1 := by
    rw [q.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap q), h0, hpre', zero_add]
  have hSupp : (I.support : Set X) = closure {η} := by
    rw [← I.range_subschemeι]
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map I.subschemeι.continuous)
    · exact closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self z))
        I.subschemeι.isClosedEmbedding.isClosed_range
  have he : I = vanishingIdeal ⟨closure {η}, isClosed_closure⟩ := by
    have hS : I.support = ⟨closure {η}, isClosed_closure⟩ := SetLike.coe_injective hSupp
    rw [← hS, vanishingIdeal_support, (isReduced_subscheme_iff_radical_eq I).mp inferInstance]
  change I.IsEffectiveCartier
  rw [he]
  exact isEffectiveCartier_vanishingIdeal_closure_singleton hη

section Descent

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {C₀ A₀ : Scheme.{u}}
  (c₀ : C₀ ⟶ Spec (.of k)) (a₀ : A₀ ⟶ Spec (.of k))

local notation "g" => Spec.algebraMap k K
local notation "C" => (pullback c₀ g : Scheme)
local notation "A" => (pullback a₀ g : Scheme)
local notation "c" => pullback.snd c₀ g
local notation "a" => pullback.snd a₀ g
local notation "X₀" => (pullback c₀ a₀ : Scheme)
local notation "Prod" => (pullback c a : Scheme)
local notation "δ" => productDescent c₀ a₀ g

/-- Base change of the ambient product gives a pullback square over the first curve. -/
theorem isPullback_productDescent_fst :
    IsPullback δ (pullback.fst c a) (pullback.fst c₀ a₀) (pullback.fst c₀ g) :=
  (isPullback_productDescent c₀ a₀ g).flip.of_bot (by simp [productDescent])
    (IsPullback.of_hasPullback c₀ g)

/-- Base change of the ambient product gives a pullback square over the parameter. -/
theorem isPullback_productDescent_snd :
    IsPullback δ (pullback.snd c a) (pullback.snd c₀ a₀) (pullback.fst a₀ g) := by
  have h := (isPullback_productDescent c₀ a₀ g).flip
  rw [show pullback.fst c a ≫ c = pullback.snd c a ≫ a from pullback.condition,
    show pullback.fst c₀ a₀ ≫ c₀ = pullback.snd c₀ a₀ ≫ a₀ from pullback.condition] at h
  exact h.of_bot (by simp [productDescent]) (IsPullback.of_hasPullback a₀ g)

set_option backward.isDefEq.respectTransparency false in
/-- Every geometric component of an irreducible descended divisor dominates
the curve if the original divisor does. -/
theorem dense_firstProjection_image_geometric_component_of_comap
    [IsGalois k K] [IsIntegral C] [IsProper c₀] [IsProper a₀]
    (I₀ : (X₀).IdealSheafData) [IrreducibleSpace I₀.subscheme]
    (hSurj : Surjective (I₀.subschemeι ≫ pullback.fst c₀ a₀)) :
    let Z := I₀.comap δ
    ∀ z ∈ genericPoints Z.subscheme, Dense ((Z.subschemeι ≫ pullback.fst c a) '' closure {z}) := by
  dsimp only
  let Z := I₀.comap δ
  let j := Z.subschemeι
  let p := pullback.fst c a
  let P := (I₀.isPullback_comap_subschemeι δ).flip.paste_vert
    (isPullback_productDescent_fst c₀ a₀)
  have hp : Surjective (j ≫ p) := MorphismProperty.of_isPullback (P := @Surjective) P hSurj
  intro z hz
  obtain ⟨x, hx⟩ := (j ≫ p).surjective (genericPoint C)
  let U : Set Prod := j '' irreducibleComponent x
  let V : Set Prod := j '' closure {z}
  have hU : U ∈ ambientDivisorComponents Z := ⟨_, irreducibleComponent_mem_irreducibleComponents x, rfl⟩
  have hV : V ∈ ambientDivisorComponents Z :=
    ⟨_, TauCeti.bijOn_closure_singleton_genericPoints.mapsTo hz, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_galoisOnProduct_image_eq_of_comap c₀ a₀ I₀ hU hV
  have hxU : j x ∈ U := ⟨x, mem_irreducibleComponent, rfl⟩
  have hxV : galoisOnProduct c₀ a₀ σ (j x) ∈ V := hσ ▸ Set.mem_image_of_mem _ hxU
  obtain ⟨y, hy, hyx⟩ := hxV
  have hF : p (galoisOnProduct c₀ a₀ σ (j x)) = genericPoint C := by
    change (galoisOnProduct c₀ a₀ σ ≫ p) (j x) = _
    rw [galoisOnProduct_fst]
    change galoisOnBaseChange c₀ σ ((j ≫ p) x) = _
    rw [hx, isDominant_iff_genericPoint_eq.mp (inferInstance : IsDominant (galoisOnBaseChange c₀ σ))]
  refine (dense_iff_closure_eq.mpr (genericPoint_closure C)).mono ?_
  intro w hw
  rw [Set.mem_singleton_iff.mp hw]
  exact ⟨y, hy, by change p (j y) = _; rw [hyx, hF]⟩

end Descent

#print axioms isEffectiveCartier_ker_of_integral_finite_dominant
#print axioms dense_firstProjection_image_geometric_component_of_comap

end
end GonalityDensity

