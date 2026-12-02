import IgusaAuxiliaryAffineCurve

/-! # The small tame moduli scheme in the Section 7 quotient construction -/

open AlgebraicGeometry CategoryTheory TauCeti
open IgusaGonality IgusaMarkedTower IgusaAuxiliaryModuli IgusaAuxiliaryCurve
open scoped MatrixGroups

namespace IgusaAuxiliaryModuli

noncomputable section

open Matrix

variable {K : Type} [Field K] [IsAlgClosed K] {p N M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M) (hNM : N ∣ M)

local notation "hs" => Theorem12.tameComponent_stable T
local notation "P" => tameCoarseπ T hs hNM

private abbrev J (p : ℕ) :=
  Subgroup.comap (tameReduction p 0 hNM) (⊥ : Subgroup (LevelGroup p 0 N))

private abbrev zeroProjection : T.base ⟶ affineQuotient T hNM 0 ⊥ :=
  affineProjection T hNM 0 ⊥

local notation "Q" => zeroProjection T hNM

private def toPresentationKernel {p : ℕ} (g : smallKernel hNM) : J hNM p :=
  ⟨(1, g.val), by
    change tameReduction p 0 hNM (1, g.val) = 1
    exact Prod.ext rfl (show SpecialLinearGroup.map _ g.val = 1 from g.property)⟩

private def fromPresentationKernel {p : ℕ} (g : J hNM p) : smallKernel hNM :=
  ⟨g.val.2, congrArg Prod.snd
    (show tameReduction p 0 hNM g.val = 1 from g.property)⟩

private theorem toPresentationKernel_action (g : smallKernel hNM) :
    (presentationAction T hNM 0 ⊥ (toPresentationKernel hNM g)).asIso.hom =
      (smallSchemeAction T hs hNM g).asIso.hom := rfl

private theorem fromPresentationKernel_action (g : J hNM p) :
    (smallSchemeAction T hs hNM (fromPresentationKernel hNM g)).asIso.hom =
      (presentationAction T hNM 0 ⊥ g).asIso.hom := rfl

private theorem exists_hom :
    ∃! h : tameCoarse T hs hNM ⟶ affineQuotient T hNM 0 ⊥, P ≫ h = Q :=
  affineSchemeQuotient_universal (smallSchemeAction T hs hNM) Q fun g ↦ by
    rw [← toPresentationKernel_action T hNM g]
    exact affineSchemeQuotientπ_invariant (presentationAction T hNM 0 ⊥) _

private theorem exists_inv :
    ∃! h : affineQuotient T hNM 0 ⊥ ⟶ tameCoarse T hs hNM, Q ≫ h = P :=
  affineSchemeQuotient_universal (presentationAction T hNM 0 ⊥) P fun g ↦ by
    rw [← fromPresentationKernel_action T hNM g]
    exact affineSchemeQuotientπ_invariant (smallSchemeAction T hs hNM) _

/-- At exponent zero the trivial-subgroup chart of Section 7 is the actual invariant
scheme classifying small-level elliptic objects. -/
def tameCoarseIsoZero : tameCoarse T hs hNM ≅ affineQuotient T hNM 0 ⊥ where
  hom := (exists_hom T hNM).exists.choose
  inv := (exists_inv T hNM).exists.choose
  hom_inv_id := by
    apply (cancel_epi P).mp
    rw [← Category.assoc, (exists_hom T hNM).exists.choose_spec,
      (exists_inv T hNM).exists.choose_spec, Category.comp_id]
  inv_hom_id := by
    have : Epi Q := inferInstanceAs (Epi (affineProjection T hNM 0 ⊥))
    apply (cancel_epi Q).mp
    rw [← Category.assoc, (exists_inv T hNM).exists.choose_spec,
      (exists_hom T hNM).exists.choose_spec, Category.comp_id]

/-- The isomorphism sends the coarse projection to the Section 7 projection. -/
@[reassoc] theorem tameCoarseIsoZero_hom_projection :
    P ≫ (tameCoarseIsoZero T hNM).hom = Q :=
  (exists_hom T hNM).exists.choose_spec

@[reassoc] theorem tameCoarseIsoZero_inv_projection :
    Q ≫ (tameCoarseIsoZero T hNM).inv = P :=
  (exists_inv T hNM).exists.choose_spec

/-- The comparison is an isomorphism over the field of definition. -/
@[reassoc] theorem tameCoarseIsoZero_hom_over :
    (tameCoarseIsoZero T hNM).hom ≫ (affineQuotient T hNM 0 ⊥ ↘ Spec (.of K)) =
      tameCoarseBase T hs hNM := by
  apply (cancel_epi P).mp
  rw [← Category.assoc, tameCoarseIsoZero_hom_projection, tameCoarseπ_base]
  exact (affineSchemeQuotient_universal (presentationAction T hNM 0 ⊥) _
    (fun g => chartAction_over T 0 g.1)).exists.choose_spec

#print axioms tameCoarseIsoZero_hom_projection
#print axioms tameCoarseIsoZero_hom_over

end
end IgusaAuxiliaryModuli
