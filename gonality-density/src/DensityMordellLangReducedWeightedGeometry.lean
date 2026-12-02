import DensityMordellLangOrderedGapReduction
import DensityMordellLangWeightedBaseChange
import DensityMordellLangQuotientRound4TranslatedCover
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Weighted differences on the actual reduced closed subvarieties
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

local notation "B" => Spec (CommRingCat.of k)
local notation "E" => Spec (CommRingCat.of L)
local notation "g" => Spec.algebraMap k L
local notation "BC" => Over.pullback g

/-- The closed immersion of the canonical reduced subscheme associated to a closed locus. -/
abbrev mordellLangReducedInclusion (J : AbelianVariety k) (Z : Set J.toScheme)
    (hZ : IsClosed Z) : mordellLangReducedSubvariety J Z hZ ⟶ J.toOver :=
  Over.homMk (Scheme.IdealSheafData.vanishingIdeal (X := J.toScheme) ⟨Z, hZ⟩).subschemeι

theorem range_mordellLangReducedInclusion (J : AbelianVariety k) (Z : Set J.toScheme)
    (hZ : IsClosed Z) : Set.range (mordellLangReducedInclusion J Z hZ).left = Z := by
  change Set.range (Scheme.IdealSheafData.vanishingIdeal (X := J.toScheme) ⟨Z, hZ⟩).subschemeι = Z
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem isClosedImmersion_mordellLangReducedInclusion (J : AbelianVariety k) (Z : Set J.toScheme)
    (hZ : IsClosed Z) : IsClosedImmersion (mordellLangReducedInclusion J Z hZ).left :=
  inferInstanceAs (IsClosedImmersion
    (Scheme.IdealSheafData.vanishingIdeal (X := J.toScheme) ⟨Z, hZ⟩).subschemeι)

set_option backward.isDefEq.respectTransparency false in
/-- The geometric closed locus of the reduced subvariety is the inverse
image of its ground-field locus. -/
theorem range_baseChange_mordellLangReducedInclusion (J : AbelianVariety k)
    (Z : Set J.toScheme) (hZ : IsClosed Z) :
    Set.range ((BC).map (mordellLangReducedInclusion J Z hZ)).left =
      abelianBaseChangeProjection (L := L) J ⁻¹' Z := by
  rw [Scheme.Pullback.range_fst_of_isPullback
    (Over.isPullback_pullback_map_left g (mordellLangReducedInclusion J Z hZ)),
    range_mordellLangReducedInclusion]
  rfl

private theorem exists_positive_nat_le_bound_of_ne_top {d : WithBot ℕ∞} (hd : d ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ d ≤ (n : WithBot ℕ∞) := by
  cases d using WithBot.recBotCoe with
  | bot => exact ⟨1, by decide, bot_le⟩
  | coe a =>
    have h : a ≠ ⊤ := fun h ↦ hd (congrArg (fun t : ℕ∞ ↦ (t : WithBot ℕ∞)) h)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h
    refine ⟨m + 1, Nat.zero_lt_succ _, WithBot.coe_le_coe.mpr ?_⟩
    rw [← hm]
    exact_mod_cast Nat.le_succ m

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- For a geometrically integral closed subvariety with finite geometric
stabilizer, one positive arity works for the finite-open weighted difference
theorem for each positive tuple of weights. -/
theorem exists_finite_open_weightedAbelianDifference_of_geometricallyIntegral
    [IsAlgClosed L] [CharZero L] {J : AbelianVariety k} {X : Over B}
    (i : X ⟶ J.toOver) [IsClosedImmersion i.left] [GeometricallyIntegral X.hom]
    (hStab : (translationStabilizerLocus (J.baseChange L) (Set.range ((BC).map i).left)).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : Fin (n + 1) → ℕ, (∀ j, 0 < a j) →
      let d := (weightedAbelianDifference (fun _ : Fin (n + 1) ↦ i) a).left
      ∃ V : d.image.Opens, (V : Set d.image).Nonempty ∧
        IsFinite (d.toImage ∣_ V) ∧ Surjective (d.toImage ∣_ V) := by
  let Y := (BC).obj X
  have hProper : IsProper X.hom := by rw [← Over.w i]; infer_instance
  have hYProper : IsProper Y.hom := inferInstanceAs (IsProper (pullback.snd X.hom g))
  have hYInt : GeometricallyIntegral Y.hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom g))
  have hYComp : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have hYIntegral : IsIntegral Y.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  have hYNontop := topologicalKrullDim_ne_top_of_locallyOfFiniteType Y.hom
  obtain ⟨n, hn, hDim⟩ := exists_positive_nat_le_bound_of_ne_top hYNontop
  have hJaco : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set Y.left).Nonempty) isOpen_univ.isLocallyClosed
  obtain ⟨s, hs, _⟩ := exists_rational_section_of_isClosed Y.hom y hy
  let x₀ : 𝟙_ (Over E) ⟶ Y := Over.homMk s hs
  have hIrr : IsIrreducible (Set.range ((BC).map i).left) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ Y.left).image _ ((BC).map i).left.continuous.continuousOn
  refine ⟨n, hn, fun a ha ↦ ?_⟩
  exact exists_finite_open_groundField_weightedAbelianDifference
    J (fun _ : Fin (n + 1) ↦ i) a
    (fun j ↦ (Nat.cast_ne_zero.mpr (ha j).ne').isUnit) x₀ hDim
    (fun _ ↦ hIrr) (fun _ ↦ hStab)

set_option backward.isDefEq.respectTransparency false in
/-- The exact weighted-difference geometry applies to the reduced closed
models in the arithmetic finite-stabilizer hypothesis. -/
theorem exists_finite_open_weightedAbelianDifference_of_reducedSubvariety
    [IsAlgClosed L] [CharZero L] (J : AbelianVariety k)
    (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hInt : GeometricallyIntegral (mordellLangReducedSubvariety J Z hZ).hom)
    (hStab : (translationStabilizerLocus (J.baseChange L)
      (abelianBaseChangeProjection (L := L) J ⁻¹' Z)).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : Fin (n + 1) → ℕ, (∀ j, 0 < a j) →
      let d := (weightedAbelianDifference
        (fun _ : Fin (n + 1) ↦ mordellLangReducedInclusion J Z hZ) a).left
      ∃ V : d.image.Opens, (V : Set d.image).Nonempty ∧
        IsFinite (d.toImage ∣_ V) ∧ Surjective (d.toImage ∣_ V) := by
  have : IsClosedImmersion (mordellLangReducedInclusion J Z hZ).left :=
    isClosedImmersion_mordellLangReducedInclusion J Z hZ
  exact exists_finite_open_weightedAbelianDifference_of_geometricallyIntegral
    (L := L) (mordellLangReducedInclusion J Z hZ)
    (by rwa [range_baseChange_mordellLangReducedInclusion])

#print axioms range_mordellLangReducedInclusion
#print axioms isClosedImmersion_mordellLangReducedInclusion
#print axioms range_baseChange_mordellLangReducedInclusion
#print axioms exists_finite_open_weightedAbelianDifference_of_geometricallyIntegral
#print axioms exists_finite_open_weightedAbelianDifference_of_reducedSubvariety

end
end GonalityDensity
