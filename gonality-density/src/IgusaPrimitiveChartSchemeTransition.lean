import IgusaPrimitiveChartBaseChange

/-! # The finite flat forgetful map on primitive Igusa divisors -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaOrdinaryScheme

namespace IgusaPrimitiveChart
noncomputable section

universe u

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)
  (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

private abbrev forgetAmbient (n : ℕ) := (step E p hS (n + 1)).hom.hom.hom.left

private theorem fullIdeal_comap_step (n : ℕ) :
    (IgusaPrimitiveDivisor.fullIdeal E p hS n).comap (forgetAmbient E p hS n) =
      IgusaPrimitiveDivisor.fullIdeal E p hS (n + 1) := by
  rw [IgusaPrimitiveDivisor.fullIdeal, FamilyPullback.kernel_ideal,
    IgusaPrimitiveDivisor.fullIdeal, FamilyPullback.kernel_ideal,
    ← Scheme.IdealSheafData.comap_comp]
  rfl

private theorem smallerIdeal_comap_step (n : ℕ) :
    (IgusaPrimitiveDivisor.smallerIdeal E p hS n).comap (forgetAmbient E p hS n) =
      IgusaPrimitiveDivisor.smallerIdeal E p hS (n + 1) := by
  rw [IgusaPrimitiveDivisor.smallerIdeal, FamilyPullback.kernel_ideal,
    IgusaPrimitiveDivisor.smallerIdeal, FamilyPullback.kernel_ideal,
    ← Scheme.IdealSheafData.comap_comp]
  rfl

/-- At every step, the upper primitive divisor is the inverse image of the lower one under
the actual Verschiebung. -/
theorem primitiveIdeal_comap_step (n : ℕ) :
    (IgusaPrimitiveDivisor.primitiveIdeal E p hS n).comap (forgetAmbient E p hS n) =
      IgusaPrimitiveDivisor.primitiveIdeal E p hS (n + 1) := by
  unfold IgusaPrimitiveDivisor.primitiveIdeal
  rw [Scheme.IdealSheafData.comap_colon _ _ (FamilyPullback.smaller_cartier p hS E n).locallyPrincipal
      (IgusaPrimitiveDivisor.fullIdeal_le_smallerIdeal E p hS n)]
  · rw [fullIdeal_comap_step, smallerIdeal_comap_step]
  · rw [smallerIdeal_comap_step]
    exact FamilyPullback.smaller_cartier p hS E (n + 1)

/-- The actual forgetful morphism between consecutive primitive Igusa divisors. -/
def primitiveForget (n : ℕ) :
    (IgusaPrimitiveDivisor.primitiveIdeal E p hS (n + 1)).subscheme ⟶
      (IgusaPrimitiveDivisor.primitiveIdeal E p hS n).subscheme :=
  Scheme.IdealSheafData.subschemeMap _ _ (forgetAmbient E p hS n)
    (by rw [← primitiveIdeal_comap_step]; exact Scheme.IdealSheafData.le_map_comap _ _)

private theorem subschemeMap_isPullback_of_eq {X Y : Scheme.{u}}
    (D' : X.IdealSheafData) (D : Y.IdealSheafData) (f : X ⟶ Y)
    (h : D' = D.comap f) (hle : D ≤ D'.map f) :
    IsPullback (Scheme.IdealSheafData.subschemeMap D' D f hle) D'.subschemeι D.subschemeι f := by
  subst D'
  exact (D.isPullback_comap_subschemeι f).flip

theorem primitiveForget_isPullback (n : ℕ) :
    IsPullback (primitiveForget E p hS n)
      (IgusaPrimitiveDivisor.primitiveIdeal E p hS (n + 1)).subschemeι
      (IgusaPrimitiveDivisor.primitiveIdeal E p hS n).subschemeι
      (forgetAmbient E p hS n) :=
  subschemeMap_isPullback_of_eq _ _ _ (primitiveIdeal_comap_step E p hS n).symm _

set_option maxHeartbeats 850000 in
/-- The actual forgetful map across the supersingular fibres is finite flat of constant rank p. -/
theorem primitiveForget_finite_flat_degree (n : ℕ) :
    IsFinite (primitiveForget E p hS n) ∧ Flat (primitiveForget E p hS n) ∧
      ∀ x, (primitiveForget E p hS n).finrank x = p := by
  let f := forgetAmbient E p hS n
  let H := (primitiveForget_isPullback E p hS n).flip
  have hf := (twist E p hS (n + 1)).isogenyOfDegree_verschiebung p hS
  have : IsFinite f := hf.isIsogeny.isFinite
  have : Flat f := hf.isIsogeny.flat
  have : Surjective f := hf.isIsogeny.surjective
  have hπ : IsFinite (primitiveForget E p hS n) := MorphismProperty.of_isPullback H inferInstance
  have hflat : Flat (primitiveForget E p hS n) := MorphismProperty.of_isPullback H inferInstance
  refine ⟨hπ, hflat, fun x ↦ ?_⟩
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ H]
  exact (GroupScheme.finrank_hom_hom_left _ _).trans (hf.degree_eq _)

end
end IgusaPrimitiveChart
