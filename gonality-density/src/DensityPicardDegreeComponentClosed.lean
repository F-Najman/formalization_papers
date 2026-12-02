import DensityPicardAllDegrees
import DensityPicardDegreeComponentOpen
import DensityPicardSectionPreimmersion
import DensityPicardAbelSurjective

/-!
# Closed degree components and proper Abel morphisms

Every scheme point lies in a unique represented degree component. Each
component is open and closed. For a pointed curve with proper degree-zero
Picard scheme, every represented Abel morphism from the divisor scheme
is proper.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

section Degree

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
  [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
local notation "P" => picardScheme f
local notation "j" d => picardComponentι f d
local notation "Pri" => (picardSchemeRepresentableBy f)

variable [HasPicardScheme (C ↘ Spec (.of R))]
  [∀ d : ℤ, HasPicardComponent (C ↘ Spec (.of R)) d]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
omit [IsNoetherianRing R] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))] in
private theorem exists_mem_range_picardComponent (x : (P).left) :
    ∃ d : ℤ, x ∈ Set.range (j d).left := by
  let K := AlgebraicClosure ((P).left.residueField x)
  let a := (P).left.fromSpecAlgebraicClosure x
  let T := Over.mk (a ≫ (P).hom)
  let b : T ⟶ P := Over.homMk a rfl
  obtain ⟨d, hd⟩ := exists_degree_of_picardSection_of_isAlgClosed f T.hom ((Pri).homEquiv b)
  let c := picardComponentLift f d b hd
  have hc : c ≫ (j d) = b := picardComponentLift_comp_picardComponentι _ _ _ _
  refine ⟨d, c.left (default : Spec (.of K)), ?_⟩
  change (c ≫ (j d)).left (default : Spec (.of K)) = x
  rw [hc]
  exact (P).left.fromSpecAlgebraicClosure_apply x _

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem eq_of_mem_range_picardComponent {d e : ℤ} {x : (P).left}
    (hd : x ∈ Set.range (j d).left) (he : x ∈ Set.range (j e).left) : d = e := by
  have : IsOpenImmersion (j d).left := isOpenImmersion_picardComponentι_of_finite_to_projectiveLine π d
  have : IsOpenImmersion (j e).left := isOpenImmersion_picardComponentι_of_finite_to_projectiveLine π e
  let K := AlgebraicClosure ((P).left.residueField x)
  let a := (P).left.fromSpecAlgebraicClosure x
  let T := Over.mk (a ≫ (P).hom)
  let b : T ⟶ P := Over.homMk a rfl
  have hp : a (default : Spec (.of K)) = x := (P).left.fromSpecAlgebraicClosure_apply x _
  obtain ⟨c, hc⟩ := exists_comp_eq_of_mem_range_preimmersion (j d).left a (hp.symm ▸ hd)
  obtain ⟨k, hk⟩ := exists_comp_eq_of_mem_range_preimmersion (j e).left a (hp.symm ▸ he)
  let c' : T ⟶ picardComponent f d := Over.homMk c (by
    change c ≫ (picardComponent f d).hom = a ≫ (P).hom
    rw [← Over.w (j d), ← Category.assoc, hc])
  let k' : T ⟶ picardComponent f e := Over.homMk k (by
    change k ≫ (picardComponent f e).hom = a ≫ (P).hom
    rw [← Over.w (j e), ← Category.assoc, hk])
  have hc' : c' ≫ (j d) = b := Over.OverMorphism.ext hc
  have hk' : k' ≫ (j e) = b := Over.OverMorphism.ext hk
  have hd' : (Pri).homEquiv b ∈ (relativePicardDegreeFppfSubfunctor f d).obj (op T) := by
    rw [← hc', picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
    exact ((picardComponentRepresentableBy f d).homEquiv c').property
  have he' : (Pri).homEquiv b ∈ (relativePicardDegreeFppfSubfunctor f e).obj (op T) := by
    rw [← hk', picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
    exact ((picardComponentRepresentableBy f e).homEquiv k').property
  have : Nonempty T.left := inferInstanceAs (Nonempty (Spec (.of K)))
  exact eq_of_mem_relativePicardDegreeFppfSubfunctor_obj f (T := op T) hd' he'

include π in
set_option backward.isDefEq.respectTransparency false in
/-- The degree component of the full relative Picard scheme is also a
closed subscheme. -/
theorem isClosedImmersion_picardComponentι_of_finite_to_projectiveLine (d : ℤ) :
    IsClosedImmersion (j d).left := by
  have : IsOpenImmersion (j d).left := isOpenImmersion_picardComponentι_of_finite_to_projectiveLine π d
  apply IsClosedImmersion.of_isPreimmersion
  rw [← isOpen_compl_iff]
  have heq : (Set.range (j d).left)ᶜ =
      ⋃ i : { i : ℤ // i ≠ d }, Set.range (j i.val).left := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := exists_mem_range_picardComponent x
      have hn : i ≠ d := fun h ↦ hx (h ▸ hi)
      exact Set.mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩
    · intro hx hd
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact i.property (eq_of_mem_range_picardComponent π hi hd)
  rw [heq]
  refine isOpen_iUnion fun i ↦ ?_
  have : IsOpenImmersion (j i.val).left :=
    isOpenImmersion_picardComponentι_of_finite_to_projectiveLine π i.val
  exact (j i.val).left.isOpenEmbedding.isOpen_range

include π in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The actual Abel morphism is proper for a pointed curve whose
degree-zero Picard scheme is proper over the base. -/
theorem isProper_effectiveDivisorAbelMorphism_of_pointed
    [IsProper (picardComponent f 0).hom] (s : S ⟶ C) (hs : s ≫ f = 𝟙 S)
    (d : ℕ) {H : Over S}
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    IsProper (effectiveDivisorAbelMorphism f r).left := by
  let rP := picardComponentRepresentableBy f (d : ℤ)
  let a := effectiveDivisorComponentAbelMorphism f r rP
  have hβ : a ≫ (j (d : ℤ)) = effectiveDivisorAbelMorphism f r := by
    apply (Pri).homEquiv.injective
    rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
    have ha := homEquiv_comp_effectiveDivisorComponentAbelMorphism f r rP (𝟙 H)
    have hb := homEquiv_comp_effectiveDivisorAbelMorphism f r (𝟙 H)
    simpa only [Category.id_comp] using ha.trans hb.symm
  have : IsProper H.hom := isProper_singleDegreeDivisorRepresentative f d r
  have : IsProper (picardComponent f (d : ℤ)).hom := isProper_picardComponent_of_section f s hs
  have : IsProper (a.left ≫ (picardComponent f (d : ℤ)).hom) := by
    rw [Over.w a]
    infer_instance
  have : IsProper a.left := IsProper.of_comp a.left (picardComponent f (d : ℤ)).hom
  have : IsClosedImmersion (j (d : ℤ)).left :=
    isClosedImmersion_picardComponentι_of_finite_to_projectiveLine π _
  rw [← hβ]
  exact inferInstanceAs (IsProper (a.left ≫ (j (d : ℤ)).left))

end Degree

#print axioms isClosedImmersion_picardComponentι_of_finite_to_projectiveLine
#print axioms isProper_effectiveDivisorAbelMorphism_of_pointed

end
end GonalityDensity
