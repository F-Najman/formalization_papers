import DensityCubeAbelianProjectivityCharts
import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # A translated affine open contains a whole fibre of the finite parameter chart -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- A nonempty open of an irreducible finite cover contains a whole fibre over a closed
point, when the irreducible target is Jacobson. -/
theorem exists_closed_fibre_subset_open_of_finite_surjective
    {W V : Scheme.{u}} [IrreducibleSpace W] [IrreducibleSpace V] [JacobsonSpace V]
    (p : W ⟶ V) [IsFinite p] [Surjective p] {U : W.Opens}
    (hne : (U : Set W).Nonempty) :
    ∃ v : V, IsClosed ({v} : Set V) ∧ ∀ w : W, p w = v → w ∈ U := by
  have hη : p (genericPoint W) = genericPoint V := p.genericPoint_eq_of_isDominant
  have hU : genericPoint W ∈ U := by
    obtain ⟨w, hw⟩ := hne
    exact (genericPoint_specializes w).mem_open U.isOpen hw
  let bad : Set V := p '' (U : Set W)ᶜ
  have hbadClosed : IsClosed bad := p.isClosedMap _ U.isOpen.isClosed_compl
  have hηGood : genericPoint V ∈ badᶜ := by
    change genericPoint V ∉ bad
    rintro ⟨w, hw, hwp⟩
    have h := (p.isDiscrete_preimage_singleton (genericPoint V)).eq_of_specializes
      (genericPoint_specializes w) hη hwp
    exact hw (h ▸ hU)
  obtain ⟨v, hv, hvClosed⟩ := nonempty_inter_closedPoints ⟨genericPoint V, hηGood⟩
    hbadClosed.isOpen_compl.isLocallyClosed
  refine ⟨v, hvClosed, fun w hw ↦ ?_⟩
  by_contra hwU
  exact hv ⟨w, hwU, hw⟩

variable {k : Type u} [Field k] [IsAlgClosed k] (A : AbelianVariety k)
    (P : AbelianFiniteFlatParameter A)

local notation "B" => Spec (.of k)
local notation "V" => Spec (.of (Localization.Away P.denominator))
local notation "b" => Spec.algebraMap k (Localization.Away P.denominator)
local notation "W" => P.chart
local notation "p" => P.parameterMap
local notation "j" => P.immersion

/-- Every rational point of the abelian variety has a rational parameter whose entire
finite fibre lies in the inverse translate of a chosen nonempty open. -/
theorem exists_rational_parameter_whole_translated_fibre
    {U : A.toScheme.Opens} (hne : (U : Set A.toScheme).Nonempty)
    (x : 𝟙_ (Over (B)) ⟶ A.toOver) :
    ∃ (v : B ⟶ V), v ≫ (b) = 𝟙 _ ∧
      ∀ w : W, p w = v (IsLocalRing.closedPoint k) →
        (j ≫ (leftTranslation x).hom.left) w ∈ U := by
  have := P.nonempty
  have := P.isOpenImmersion_immersion
  have := P.parameterMap_finite
  have := P.parameterMap_surjective
  have : IrreducibleSpace W := (j).isOpenEmbedding.irreducibleSpace
  have : IsDomain (Localization.Away P.denominator) :=
    IsLocalization.Away.isDomain _ P.denominator_ne_zero
  have : IrreducibleSpace (V) := inferInstance
  have hb : LocallyOfFiniteType (b) := by
    rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : JacobsonSpace (V) := LocallyOfFiniteType.jacobsonSpace (b)
  let t := (leftTranslation x).hom.left
  have ht : IsIso t := inferInstanceAs (IsIso (((Over.forget _).mapIso (leftTranslation x)).hom))
  have hOpenImm : IsOpenImmersion (j ≫ t) := inferInstance
  have hO : ((j ≫ t) ⁻¹ᵁ U : Set W).Nonempty := by
    obtain ⟨z, hz, hUz⟩ := U.isOpen.dense hne |>.inter_open_nonempty _
      (j ≫ t).isOpenEmbedding.isOpen_range (Set.range_nonempty _)
    obtain ⟨w, rfl⟩ := hz
    exact ⟨w, hUz⟩
  obtain ⟨v, hv, hf⟩ := exists_closed_fibre_subset_open_of_finite_surjective (p) hO
  let a := (pointEquivClosedPoint (b)).symm ⟨v, hv⟩
  have ha : a.val (IsLocalRing.closedPoint k) = v :=
    congrArg Subtype.val ((pointEquivClosedPoint (b)).apply_symm_apply ⟨v, hv⟩)
  refine ⟨a.val, a.property, fun w hw ↦ ?_⟩
  exact hf w (hw.trans ha)

#print axioms exists_closed_fibre_subset_open_of_finite_surjective
#print axioms exists_rational_parameter_whole_translated_fibre

end
end GonalityDensity
