import DensityGeometricHorizontalFamily
import DensityHorizontalCartierSelection
import DensityRegularLocalFactorial

/-! # The bounded descended horizontal Cartier divisor of an Abel family -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace GonalityDensity

universe u

noncomputable section

set_option maxHeartbeats 1500000

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  {C₀ A₀ : Scheme.{u}} [C₀.Over (Spec (.of k))] [C₀.IsCurveOver k]
  [SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k))]
  [GeometricallyIntegral (C₀ ↘ Spec (.of k))]
  (a₀ : A₀ ⟶ Spec (.of k)) [IsProper a₀] [Smooth a₀] [GeometricallyIntegral a₀]

local notation "c₀" => (C₀ ↘ Spec (CommRingCat.of k))
local notation "g" => Spec.algebraMap k K
local notation "X₀" => (pullback c₀ a₀ : Scheme)
local notation "C" => (pullback c₀ g : Scheme)
local notation "A" => (pullback a₀ g : Scheme)
local notation "c" => pullback.snd c₀ g
local notation "a" => pullback.snd a₀ g
local notation "p₀" => pullback.fst c₀ a₀
local notation "q₀" => pullback.snd c₀ a₀
local notation "p" => pullback.fst c a
local notation "q" => pullback.snd c a
local notation "δ" => productDescent c₀ a₀ g

set_option backward.isDefEq.respectTransparency false in
/-- A degree-`d` effective family which dominates the curve contains a prime
horizontal Cartier divisor. After field base change its relative rank stays
bounded by `d` and every irreducible component still dominates the curve. -/
theorem exists_bounded_descended_horizontal_cartier_of_surjective_divisorFamily
    (d : ℕ)
    (D : (relativeEffectiveCartierDegreeSubfunctor c₀ d).toFunctor.obj (op (Over.mk a₀)))
    (hDom : Function.Surjective (D.val.val.subschemeι ≫ pullback.snd a₀ c₀)) :
    ∃ I₀ : (X₀).IdealSheafData, I₀.IsEffectiveCartier ∧ IsIntegral I₀.subscheme ∧
      IsFinite ((I₀.comap δ).subschemeι ≫ q) ∧
      Surjective ((I₀.comap δ).subschemeι ≫ q) ∧
      Surjective ((I₀.comap δ).subschemeι ≫ p) ∧
      (∀ y : A, ((I₀.comap δ).subschemeι ≫ q).finrank y ≤ d) ∧
      ∀ z ∈ genericPoints (I₀.comap δ).subscheme,
        Dense (((I₀.comap δ).subschemeι ≫ p) '' closure {z}) := by
  let Ibase := D.val.val
  let pBase := Ibase.subschemeι ≫ pullback.snd a₀ c₀
  let fBase := Ibase.subschemeι ≫ pullback.fst a₀ c₀
  have hCartBase := (mem_relativeEffectiveCartierSubfunctor_obj_iff c₀).mp D.val.property
  have : IsFinite fBase := hCartBase.isFinite
  have : Flat fBase := hCartBase.flat
  have : IsProper pBase := inferInstanceAs
    (IsProper (Ibase.subschemeι ≫ pullback.snd a₀ c₀))
  have : IsIntegral A₀ := GeometricallyIntegral.isIntegral_of_subsingleton a₀
  have : IsLocallyNoetherian Ibase.subscheme := LocallyOfFiniteType.isLocallyNoetherian (fBase ≫ a₀)
  have : CompactSpace Ibase.subscheme := QuasiCompact.compactSpace_of_compactSpace (fBase ≫ a₀)
  have : IsNoetherian Ibase.subscheme := ⟨⟩
  have : NoetherianSpace Ibase.subscheme := inferInstance
  obtain ⟨x, hx⟩ := hDom (genericPoint C₀)
  have hmem : x ∈ ⋃₀ irreducibleComponents Ibase.subscheme := by
    rw [sUnion_irreducibleComponents]
    trivial
  obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hmem
  have hImage : pBase '' W = Set.univ := by
    have hClosed := pBase.isClosedMap W (isClosed_of_mem_irreducibleComponents W hW)
    have hgen : genericPoint C₀ ∈ pBase '' W := ⟨x, hxW, hx⟩
    exact Set.eq_univ_of_forall fun y ↦ (genericPoint_specializes y).mem_closed hClosed hgen
  obtain ⟨Z, i, hZ, hi, _, hsP, hf, hsQ, hFibreRank⟩ :=
    exists_reduced_horizontal_subscheme pBase fBase hW hImage
  have hRank (y : A₀) : finiteFibreDegree (i ≫ fBase) y ≤ d :=
    (hFibreRank y).trans_eq (congrFun D.property y)
  let E := pullbackSymmetry a₀ c₀
  let j := i ≫ D.val.val.subschemeι ≫ E.hom
  let I₀ := j.ker
  have hs : IsClosedImmersion j := inferInstanceAs
    (IsClosedImmersion (i ≫ D.val.val.subschemeι ≫ E.hom))
  have hP : j ≫ p₀ = i ≫ D.val.val.subschemeι ≫ pullback.snd a₀ c₀ := by
    simp [j, E]
  have hQ : j ≫ q₀ = i ≫ D.val.val.subschemeι ≫ pullback.fst a₀ c₀ := by
    simp [j, E]
  let θ : Z ≅ I₀.subscheme := asIso j.toImage
  have hθ : θ.hom ≫ I₀.subschemeι = j := j.toImage_imageι
  have hP' : θ.hom ≫ I₀.subschemeι ≫ p₀ = j ≫ p₀ := by rw [← Category.assoc, hθ]
  have hQ' : θ.hom ≫ I₀.subschemeι ≫ q₀ = j ≫ q₀ := by rw [← Category.assoc, hθ]
  have : IsIntegral I₀.subscheme := IsIntegral.of_isIso θ.hom
  have : Surjective (j ≫ p₀) := ⟨by simpa only [hP, Category.assoc] using hsP⟩
  have : Surjective (j ≫ q₀) := ⟨by simpa only [hQ, Category.assoc] using hsQ⟩
  have : IsFinite (j ≫ q₀) := by simpa only [hQ, Category.assoc] using hf
  have : Surjective (I₀.subschemeι ≫ p₀) :=
    (MorphismProperty.cancel_left_of_respectsIso @Surjective θ.hom _).mp
      (hP'.symm ▸ inferInstanceAs (Surjective (j ≫ p₀)))
  have : Surjective (I₀.subschemeι ≫ q₀) :=
    (MorphismProperty.cancel_left_of_respectsIso @Surjective θ.hom _).mp
      (hQ'.symm ▸ inferInstanceAs (Surjective (j ≫ q₀)))
  have : IsFinite (I₀.subschemeι ≫ q₀) :=
    (MorphismProperty.cancel_left_of_respectsIso @IsFinite θ.hom _).mp
      (hQ'.symm ▸ inferInstanceAs (IsFinite (j ≫ q₀)))
  have : GeometricallyIntegral q₀ := inferInstanceAs (GeometricallyIntegral (pullback.snd c₀ a₀))
  have : SmoothOfRelativeDimension 1 q₀ := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd c₀ a₀))
  have : Smooth q₀ := SmoothOfRelativeDimension.smooth 1 q₀
  have : IsLocallyNoetherian A₀ := LocallyOfFiniteType.isLocallyNoetherian a₀
  have : Flat q₀ := inferInstance
  have : IsIntegral (X₀) := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q₀
  have : IsLocallyNoetherian (X₀) := LocallyOfFiniteType.isLocallyNoetherian (q₀ ≫ a₀)
  have : CompactSpace A₀ := QuasiCompact.compactSpace_of_compactSpace a₀
  have : CompactSpace (X₀) := QuasiCompact.compactSpace_of_compactSpace q₀
  have : IsNoetherian (X₀) := ⟨⟩
  have : ∀ y : X₀, UniqueFactorizationMonoid ((X₀).presheaf.stalk y) := fun y ↦ by
    have := isRegularLocalRing_stalk_of_smooth (q₀ ≫ a₀) y
    exact uniqueFactorizationMonoid_of_regularLocalRing _
  have hCart : I₀.IsEffectiveCartier :=
    isEffectiveCartier_ker_of_integral_finite_dominant q₀ j
  have : ∀ y : A₀, IsRegularLocalRing (A₀.presheaf.stalk y) := fun y ↦
    isRegularLocalRing_stalk_of_smooth a₀ y
  have : Flat (I₀.subschemeι ≫ q₀) := flat_finite_cartier_of_smooth_relative_curve q₀ hCart
  have : Flat (j ≫ q₀) := hQ' ▸ inferInstanceAs (Flat (θ.hom ≫ I₀.subschemeι ≫ q₀))
  let I := I₀.comap δ
  have hpullP := (I₀.isPullback_comap_subschemeι δ).flip.paste_vert
    (isPullback_productDescent_fst c₀ a₀)
  have hpullQ := (I₀.isPullback_comap_subschemeι δ).flip.paste_vert
    (isPullback_productDescent_snd c₀ a₀)
  have hfin : IsFinite (I.subschemeι ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hpullQ inferInstance
  have hsurjQ : Surjective (I.subschemeι ≫ q) :=
    MorphismProperty.of_isPullback (P := @Surjective) hpullQ inferInstance
  have hsurjP : Surjective (I.subschemeι ≫ p) :=
    MorphismProperty.of_isPullback (P := @Surjective) hpullP inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  refine ⟨I₀, hCart, inferInstance, hfin, hsurjQ, hsurjP, ?_, ?_⟩
  · intro y
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpullQ,
      ← Scheme.Hom.finrank_comp_left_of_isIso θ.hom (I₀.subschemeι ≫ q₀), hQ',
      ← finiteFibreDegree_eq_finrank (j ≫ q₀), hQ]
    simpa only [Category.assoc] using (hRank (pullback.fst a₀ g y))
  · exact dense_firstProjection_image_geometric_component_of_comap c₀ a₀ I₀ inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- A degree-`d` effective family with monic Abel-class map contains a prime
horizontal Cartier divisor. After field base change its relative rank stays
bounded by `d` and every irreducible component still dominates the curve. -/
theorem exists_bounded_descended_horizontal_cartier_of_mono_abelClass
    [Nontrivial A₀] [HasPicardScheme c₀] (d : ℕ)
    (D : (relativeEffectiveCartierDegreeSubfunctor c₀ d).toFunctor.obj (op (Over.mk a₀)))
    (b : Over.mk a₀ ⟶ picardScheme c₀) [Mono b]
    (hb : effectiveDivisorPicardClass c₀ D = (picardSchemeRepresentableBy c₀).homEquiv b) :
    ∃ I₀ : (X₀).IdealSheafData, I₀.IsEffectiveCartier ∧ IsIntegral I₀.subscheme ∧
      IsFinite ((I₀.comap δ).subschemeι ≫ q) ∧
      Surjective ((I₀.comap δ).subschemeι ≫ q) ∧
      Surjective ((I₀.comap δ).subschemeι ≫ p) ∧
      (∀ y : A, ((I₀.comap δ).subschemeι ≫ q).finrank y ≤ d) ∧
      ∀ z ∈ genericPoints (I₀.comap δ).subscheme,
        Dense (((I₀.comap δ).subschemeι ≫ p) '' closure {z}) :=
  exists_bounded_descended_horizontal_cartier_of_surjective_divisorFamily a₀ d D
    (curve_projection_surjective_of_mono_abelClass a₀ d D b hb)

#print axioms exists_bounded_descended_horizontal_cartier_of_surjective_divisorFamily
#print axioms exists_bounded_descended_horizontal_cartier_of_mono_abelClass

end
end GonalityDensity
