import Theorem12FullLevelSchemeFrobenius
import SurfaceFrobeniusProjection
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree

/-! # The finite flat degree of corrected full-level Frobenius -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry IgusaPrincipalMass IgusaFullLevelUniversal

namespace Theorem12FullLevel
noncomputable section

universe u

variable {k K : Type u} [Field k] [Field K]
variable (g : Spec (.of K) ⟶ Spec (.of k)) {N : ℕ} [NeZero N]
variable (hk : (N : k) ≠ 0) (hK : (N : K) ≠ 0) (hlevel : 3 ≤ N)
variable (p : ℕ) [Fact p.Prime] [CharP k p] (hp : Nat.card k = p ^ 1)

private abbrev fullStructure (L : Type u) [Field L] (hL : (N : L) ≠ 0) :
    fullLevelScheme L N ⟶ Spec (.of L) :=
  (universalFamily L N hL hlevel).structureMap

/-- The iterate of the absolute Frobenius on the prime-field model. -/
abbrev groundFullLevelFrobenius (r : ℕ) : fullLevelScheme k N ⟶ fullLevelScheme k N :=
  (fullLevelScheme k N).iterateFrobenius p
    (Scheme.natCast_eq_zero_of_hom (fullStructure hlevel k hk)
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k))) r

include hp in
private theorem groundFullLevelFrobenius_over (r : ℕ) :
    groundFullLevelFrobenius hk hlevel p r ≫ fullStructure hlevel k hk =
      fullStructure hlevel k hk := by
  let h0 := Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p)
  have h1 : (Spec (.of k)).iterateFrobenius p h0 1 = 𝟙 _ :=
    Scheme.iterateFrobenius_spec_eq_id k 1 hp
  have hr : (Spec (.of k)).iterateFrobenius p h0 r = 𝟙 _ := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Scheme.iterateFrobenius_succ, ← Scheme.iterateFrobenius_one, h1, Category.comp_id, ih]
  change (fullLevelScheme k N).iterateFrobenius p _ r ≫ fullStructure hlevel k hk = _
  rw [Scheme.iterateFrobenius_naturality _ h0 (fullStructure hlevel k hk) r, hr, Category.comp_id]

/-- The full-level Frobenius is the base change of absolute Frobenius on the prime-field model. -/
theorem fullLevelFrobeniusPower_isPullback_projection (r : ℕ) :
    IsPullback (fullLevelFrobeniusPower g hk hK hlevel p hp r)
      (fullLevelBaseChangeProjection g hk hK hlevel)
      (fullLevelBaseChangeProjection g hk hK hlevel) (groundFullLevelFrobenius hk hlevel p r) := by
  apply IsPullback.flip
  apply IsPullback.of_bot (t := fullLevel_isPullback_baseChangeProjection g hk hK hlevel)
  · rw [fullLevelFrobeniusPower_over, groundFullLevelFrobenius_over hk hlevel p hp]
    exact fullLevel_isPullback_baseChangeProjection g hk hK hlevel
  · exact (fullLevelFrobeniusPower_projection g hk hK hlevel p hp r).symm

include hp in
/-- Squared Frobenius on the prime-field curve is finite flat of constant rank p². -/
private theorem groundFullLevelFrobeniusSquared_rank :
    IsFinite (groundFullLevelFrobenius hk hlevel p 2) ∧
      Flat (groundFullLevelFrobenius hk hlevel p 2) ∧
      ∀ y, (groundFullLevelFrobenius hk hlevel p 2).finrank y = p^2 := by
  let π := fullStructure hlevel k hk
  have hs : SmoothOfRelativeDimension 1 π := by
    change SmoothOfRelativeDimension 1 (universalFamily k N hk hlevel).structureMap
    rw [universalFamily_structureMap]
    exact fullLevelScheme_smooth k N hk hlevel
  have h := GonalityDensity.qPowerFrobenius_finite_flat_rank π p 1 1 hp
  rw [Scheme.qPowerFrobenius_eq_iterated, pow_one, hp, pow_one] at h
  change IsFinite (groundFullLevelFrobenius hk hlevel p 1) ∧
    Flat (groundFullLevelFrobenius hk hlevel p 1) ∧
    ∀ y, (groundFullLevelFrobenius hk hlevel p 1).finrank y = p at h
  have : IsFinite (groundFullLevelFrobenius hk hlevel p 1) := h.1
  have : Flat (groundFullLevelFrobenius hk hlevel p 1) := h.2.1
  have he : groundFullLevelFrobenius hk hlevel p 2 =
      groundFullLevelFrobenius hk hlevel p 1 ≫ groundFullLevelFrobenius hk hlevel p 1 := by
    change (fullLevelScheme k N).iterateFrobenius p _ (1 + 1) = _
    rw [Scheme.iterateFrobenius_succ, ← Scheme.iterateFrobenius_one]
  rw [he]
  refine ⟨inferInstance, inferInstance, fun y ↦ ?_⟩
  rw [Scheme.Hom.finrank_comp _ _ h.2.2, h.2.2, pow_two]

variable [CharP K p]

/-- Base change and the diagonal basis automorphism preserve the constant Frobenius rank. -/
theorem twistedFullLevelFrobeniusSquared_finite_flat_rank :
    IsFinite (twistedFullLevelFrobeniusSquared g hk hK hlevel p hp) ∧
      Flat (twistedFullLevelFrobeniusSquared g hk hK hlevel p hp) ∧
      ∀ y, (twistedFullLevelFrobeniusSquared g hk hK hlevel p hp).finrank y = p^2 := by
  let F := fullLevelFrobeniusPower g hk hK hlevel p hp 2
  let e := IgusaTameAction.schemeIso hK hlevel (frobeniusPairingCorrection hK p)
  have h₀ := groundFullLevelFrobeniusSquared_rank hk hlevel p hp
  have : IsFinite (groundFullLevelFrobenius hk hlevel p 2) := h₀.1
  have : Flat (groundFullLevelFrobenius hk hlevel p 2) := h₀.2.1
  have h := (fullLevelFrobeniusPower_isPullback_projection g hk hK hlevel p hp 2).flip
  have : IsFinite F := MorphismProperty.of_isPullback (P := @IsFinite) h ‹_›
  have : Flat F := MorphismProperty.of_isPullback (P := @Flat) h ‹_›
  change IsFinite (F ≫ e.hom) ∧ Flat (F ≫ e.hom) ∧ ∀ y, (F ≫ e.hom).finrank y = p^2
  refine ⟨inferInstance, inferInstance, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := e.hom.surjective y
  rw [Scheme.Hom.finrank_comp_right_of_isIso]
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ h z).trans (h₀.2.2 _)

/-- Corrected Frobenius is a universal homeomorphism of the full-level curve. -/
theorem twistedFullLevelFrobeniusSquared_isUniversalHomeomorphism :
    IsUniversalHomeomorphism (twistedFullLevelFrobeniusSquared g hk hK hlevel p hp) := by
  let F := fullLevelFrobeniusPower g hk hK hlevel p hp 2
  let e := IgusaTameAction.schemeIso hK hlevel (frobeniusPairingCorrection hK p)
  have : IsUniversalHomeomorphism (groundFullLevelFrobenius hk hlevel p 2) := inferInstance
  have : IsUniversalHomeomorphism F :=
    MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism)
      (fullLevelFrobeniusPower_isPullback_projection g hk hK hlevel p hp 2).flip ‹_›
  change IsUniversalHomeomorphism (F ≫ e.hom)
  infer_instance

/-- A Cartesian restriction of corrected Frobenius is finite flat of constant rank p². -/
theorem twistedFullLevelFrobeniusSquared_rank_of_isPullback {C D : Scheme.{u}}
    {i : C ⟶ fullLevelScheme K N} {j : D ⟶ fullLevelScheme K N} {F : C ⟶ D}
    (h : IsPullback i F (twistedFullLevelFrobeniusSquared g hk hK hlevel p hp) j) :
    IsFinite F ∧ Flat F ∧ ∀ y, F.finrank y = p^2 := by
  obtain ⟨hfin, hflat, hr⟩ := twistedFullLevelFrobeniusSquared_finite_flat_rank g hk hK hlevel p hp
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) h hfin,
    MorphismProperty.of_isPullback (P := @Flat) h hflat,
    fun y ↦ (Scheme.Hom.finrank_of_isPullback _ _ _ _ h y).trans (hr (j y))⟩

/-- The function-field degree of corrected Frobenius on an integral Cartesian restriction. -/
theorem twistedFullLevelFrobeniusSquared_functionField_degree {C D : Scheme.{u}}
    [IsIntegral C] [IsIntegral D] [C.Over (Spec (.of K))] [D.Over (Spec (.of K))]
    {i : C ⟶ fullLevelScheme K N} {j : D ⟶ fullLevelScheme K N} {F : C ⟶ D}
    [IsDominant F] [F.IsOver (Spec (.of K))]
    (h : IsPullback i F (twistedFullLevelFrobeniusSquared g hk hK hlevel p hp) j) :
    Module.finrank (F.functionFieldAlgHom K).fieldRange C.functionField = p^2 := by
  obtain ⟨hfin, hflat, hr⟩ := twistedFullLevelFrobeniusSquared_rank_of_isPullback g hk hK hlevel p hp h
  exact (F.finrank_eq_finrank_fieldRange_functionFieldMap (genericPoint D)).symm.trans (hr _)

#print axioms fullLevelFrobeniusPower_isPullback_projection
#print axioms twistedFullLevelFrobeniusSquared_finite_flat_rank
#print axioms twistedFullLevelFrobeniusSquared_isUniversalHomeomorphism
#print axioms twistedFullLevelFrobeniusSquared_functionField_degree

end
end Theorem12FullLevel
