import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Universal
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.PicardFunctor.Scheme
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# From an Abel image to a relative effective divisor

These lemmas carry a containment into a proper Abel image from a dense
generic fibre to any base change. If the special-fibre Abel map is a closed
immersion, a reduced parameter scheme lifts through it and carries the
classified finite flat relative divisor.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

/-- On a reduced source, set-theoretic containment in a closed immersion gives
a unique scheme-theoretic factorization. -/
theorem existsUnique_lift_closedImmersion_of_range_subset
    {A H P : Scheme.{u}} [IsReduced A] (a : A ⟶ P) (β : H ⟶ P) [IsClosedImmersion β]
    (h : Set.range a ⊆ Set.range β) : ∃! w : A ⟶ H, w ≫ β = a := by
  have hker : β.ker ≤ a.ker := by
    refine β.ker.le_radical.trans ?_
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    apply Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset a
    exact h.trans β.range_subset_ker_support
  refine ⟨IsClosedImmersion.lift β a hker, IsClosedImmersion.lift_fac _ _ _, ?_⟩
  intro w hw
  apply (cancel_mono β).mp
  rw [hw, IsClosedImmersion.lift_fac]

/-- A containment in a closed image extends from a dense source. In particular
this applies to a proper Abel map and a dense generic fibre. -/
theorem range_subset_closed_image_of_denseRange
    {T A H P : Scheme.{u}} (i : T ⟶ A) (a : A ⟶ P) (β : H ⟶ P)
    (hi : DenseRange i) (hβ : IsClosed (Set.range β))
    (h : Set.range (i ≫ a) ⊆ Set.range β) : Set.range a ⊆ Set.range β := by
  have ha : Set.range i ⊆ a ⁻¹' Set.range β := by
    rintro _ ⟨x, rfl⟩
    exact h ⟨x, rfl⟩
  have hc := closure_minimal ha (hβ.preimage a.continuous)
  rw [hi.closure_range] at hc
  rintro _ ⟨x, rfl⟩
  exact hc (Set.mem_univ x)

/-- Containment of scheme-theoretic ranges is preserved by a base change. -/
theorem range_subset_after_baseChange {S S' : Scheme.{u}} (t : S' ⟶ S)
    {A H P : Over S} (a : A ⟶ P) (β : H ⟶ P)
    (h : Set.range a.left ⊆ Set.range β.left) :
    Set.range ((Over.pullback t).map a).left ⊆ Set.range ((Over.pullback t).map β).left := by
  rw [Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left t a),
    Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left t β)]
  exact Set.preimage_mono h

/-- A proper image containing the generic image also contains the image on
the special fibre, with both maps base changed along the given point. -/
theorem range_subset_proper_image_after_baseChange
    {S S' G : Scheme.{u}} (t : S' ⟶ S) {A H P : Over S} (i : G ⟶ A.left)
    (a : A ⟶ P) (β : H ⟶ P) [IsProper β.left] (hi : DenseRange i)
    (h : Set.range (i ≫ a.left) ⊆ Set.range β.left) :
    Set.range ((Over.pullback t).map a).left ⊆ Set.range ((Over.pullback t).map β).left :=
  range_subset_after_baseChange t a β
    (range_subset_closed_image_of_denseRange i a.left β.left hi
      β.left.isClosedMap.isClosed_range h)

section Abel

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [RelativeDimensionLE 1 f]
  {d : ℕ} {H : Over S}
  (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

/-- The fppf Picard class of the line bundle associated to a degree-`d` divisor. -/
def effectiveDivisorPicardClass {T : Over S}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T)) :
    (relativePicardFppfSheaf f).obj.obj (op T) :=
  let hD := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property).isEffectiveCartier
  (relativePicardToFppfSheaf f).app (op T)
    (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹)

/-- The class of a degree-d divisor is natural under pullback of the base. -/
theorem effectiveDivisorPicardClass_map {T T' : Over S} (t : T ⟶ T')
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T')) :
    (relativePicardFppfSheaf f).obj.map t.op (effectiveDivisorPicardClass f D) =
      effectiveDivisorPicardClass f ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map
        t.op D) := by
  set D' := (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map t.op D
  have hD := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property).isEffectiveCartier
  have hD' := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D'.val.property).isEffectiveCartier
  simp only [effectiveDivisorPicardClass, ← NatTrans.naturality_apply,
    relativePicardAddPresheaf_map_mk, LineBundleClass.pullback_inv]
  rw [Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf hD hD']

variable [HasPicardScheme f]

/-- The degree-`d` Abel map of the represented divisor functor, with value the
class of `𝒪(D)` in the relative fppf Picard scheme. -/
def effectiveDivisorAbelMorphism : H ⟶ picardScheme f :=
  (picardSchemeRepresentableBy f).homEquiv.symm
    (effectiveDivisorPicardClass f (e.homEquiv (𝟙 H)))

theorem homEquiv_comp_effectiveDivisorAbelMorphism {T : Over S} (a : T ⟶ H) :
    (picardSchemeRepresentableBy f).homEquiv (a ≫ effectiveDivisorAbelMorphism f e) =
      effectiveDivisorPicardClass f (e.homEquiv a) := by
  rw [(picardSchemeRepresentableBy f).homEquiv_comp, effectiveDivisorAbelMorphism,
    Equiv.apply_symm_apply]
  change (relativePicardFppfSheaf f).obj.map a.op
    (effectiveDivisorPicardClass f (e.homEquiv (𝟙 H))) = _
  rw [effectiveDivisorPicardClass_map, ← e.homEquiv_comp, Category.comp_id]

/-- Factoring a morphism through a closed Abel image supplies its actual finite
flat divisor of degree `d` on the relative curve. -/
theorem exists_finite_flat_divisor_of_abel_image
    [IsClosedImmersion (effectiveDivisorAbelMorphism f e).left]
    {T : Over S} [IsReduced T.left] (a : T ⟶ picardScheme f)
    (h : Set.range a.left ⊆ Set.range (effectiveDivisorAbelMorphism f e).left) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T),
      let p := D.val.val.subschemeι ≫ pullback.fst T.hom f
      IsFinite p ∧ Flat p ∧ (∀ x, p.finrank x = d) ∧
        effectiveDivisorPicardClass f D = (picardSchemeRepresentableBy f).homEquiv a := by
  obtain ⟨w, hw, -⟩ := existsUnique_lift_closedImmersion_of_range_subset a.left
    (effectiveDivisorAbelMorphism f e).left h
  let v : T ⟶ H := Over.homMk w (by rw [← Over.w (effectiveDivisorAbelMorphism f e),
    ← Category.assoc, hw, Over.w a])
  have hv : v ≫ effectiveDivisorAbelMorphism f e = a := Over.OverMorphism.ext hw
  let D := e.homEquiv v
  let p := D.val.val.subschemeι ≫ pullback.fst T.hom f
  have hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property
  have : RelativeDimensionLE 1 (pullback.fst T.hom f) := inferInstance
  refine ⟨D, hD.isFinite, hD.flat, ?_, ?_⟩
  · exact congrFun ((mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mp D.property)
  · rw [← hv]
    exact (homEquiv_comp_effectiveDivisorAbelMorphism f e v).symm

end Abel

#print axioms range_subset_closed_image_of_denseRange
#print axioms range_subset_proper_image_after_baseChange
#print axioms exists_finite_flat_divisor_of_abel_image

end

end GonalityDensity
