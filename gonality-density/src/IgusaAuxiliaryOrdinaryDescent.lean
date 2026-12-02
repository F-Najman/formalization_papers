import IgusaAuxiliaryOrdinaryTransport
import IgusaAuxiliaryTameDescent

/-! # Tame refinement of marked positive Igusa fixed fields -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaGonality IgusaMarkedTower IgusaAuxiliaryModuli
open scoped MatrixGroups IntermediateField

namespace IgusaAuxiliaryOrdinary

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ}
    [NeZero N] [NeZero M] [Fact p.Prime] [CharP K p]
    (T : Mark K p M) (hNM : N ∣ M) (hN : (N : K) ≠ 0) (h3N : 3 ≤ N)

local notation "V" => reduceMark T hNM hN h3N
local notation "F" => forgetMarkedFamily T hNM hN h3N
local notation "hsM" => Theorem12.tameComponent_stable T
local notation "hsN" => Theorem12.tameComponent_stable (V)

private instance forgetTame_etale : Etale (tameProjection T (V) (F)) :=
  (finiteEtale_forgetMarkedBase T hNM hN h3N).2

private instance forgetTame_surjective : Surjective (tameProjection T (V) (F)) :=
  surjective_forgetMarkedBase T hNM hN h3N

variable (n : ℕ)

local notation "r" => tameReduction p (n+1) hNM
local notation "q" => positiveProjection T (V) (F) n

/-- The kernel of tame reduction acts transitively on the geometric fibres of
the positive Igusa refinement. -/
theorem positiveProjection_fibre_orbit {L : Type} [Field L] [IsAlgClosed L]
    (a b : Spec (.of L) ⟶ T.positive n) (hab : a ≫ q = b ≫ q) :
    ∃ g : (r).ker, a ≫ (T.jointIso hsM n g.1).hom = b := by
  let H := positiveProjection_isPullback T (V) (F) n
  have hw : q ≫ (V).projection n = T.projection n ≫ forgetMarkedBase T hNM hN h3N := H.w
  have hbase : (a ≫ T.projection n) ≫ forgetMarkedBase T hNM hN h3N =
      (b ≫ T.projection n) ≫ forgetMarkedBase T hNM hN h3N := by
    simpa only [Category.assoc, hw] using congrArg (· ≫ (V).projection n) hab
  obtain ⟨g, hg, h⟩ := IgusaAuxiliaryDescent.tame_fibre_orbit T hNM hN h3N _ _ hbase
  let k : LevelGroup p (n+1) M := (1,g)
  have hk : r k = 1 := Prod.ext rfl hg
  refine ⟨⟨k, hk⟩, H.hom_ext ?_ ?_⟩
  · have heq : T.jointMap hsM n k ≫ q = q ≫ (V).jointMap hsN n (r k) :=
      positiveProjection_jointMap T (V) (F) hsM hsN n hNM k
        (forgetMarkedFamily_equivariant T hNM hN h3N hsM hsN k.2)
    change (a ≫ T.jointMap hsM n k) ≫ q = _
    rw [Category.assoc, heq, hk, Mark.jointMap_one, Category.comp_id, hab]
  · change (a ≫ T.jointMap hsM n k) ≫ T.projection n = _
    rw [Category.assoc, projection_jointMap, ← Category.assoc]
    exact h

private theorem positiveProjection_equivariant (g : LevelGroup p (n+1) M)
    (x : ((V).positive n).functionField) :
    T.jointFieldAction hsM n g ((q).functionFieldAlgHom K x) =
      (q).functionFieldAlgHom K ((V).jointFieldAction hsN n (r g) x) :=
  positiveProjection_jointFieldAction T (V) (F) hsM hsN n hNM g
    (forgetMarkedFamily_equivariant T hNM hN h3N hsM hsN g.2) x

/-- The lower positive field pulls back to the fixed field of the tame congruence kernel. -/
theorem positiveProjection_fieldRange :
    ((q).functionFieldAlgHom K).fieldRange = T.jointFixed hsM n (r).ker := by
  ext x
  change x ∈ ((q).functionFieldAlgHom K).fieldRange ↔
    x ∈ IntermediateField.fixedField ((r).ker.map (T.jointFieldAction hsM n))
  constructor
  · change (∃ y, (q).functionFieldAlgHom K y = x) → _
    rintro ⟨y, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, hg, rfl⟩
    have hk : r g = 1 := MonoidHom.mem_ker.mp hg
    simpa only [hk, map_one, AlgEquiv.one_apply] using
      positiveProjection_equivariant T hNM hN h3N n g y
  · intro hx
    apply IgusaAuxiliaryDescent.mem_range_of_fibre_orbit q
      (fun g : (r).ker ↦ T.jointIso hsM n g.1)
      (positiveProjection_fibre_orbit T hNM hN h3N n) x
    intro g
    exact (IntermediateField.mem_fixedField_iff _ _).mp hx _
      (Subgroup.mem_map.mpr ⟨g.1, g.property, rfl⟩)

/-- Rational-function pullback realizes the invariants of a subgroup at a fine
tame level as the corresponding invariants at its marked refinement. -/
def positive_refinement (H : Subgroup (LevelGroup p (n+1) N)) :
    (V).jointFixed hsN n H ≃ₐ[K] T.jointFixed hsM n (H.comap r) :=
  IgusaAuxiliaryDescent.fixedFieldPullbackEquiv r (T.jointFieldAction hsM n)
    ((V).jointFieldAction hsN n) ((q).functionFieldAlgHom K)
    (fun g x ↦ (positiveProjection_equivariant T hNM hN h3N n g x).symm)
    (positiveProjection_fieldRange T hNM hN h3N n)
    (tameReduction_surjective p (n+1) hNM) H

@[simp] theorem coe_positive_refinement_apply (H : Subgroup (LevelGroup p (n+1) N))
    (x : (V).jointFixed hsN n H) :
    (positive_refinement T hNM hN h3N n H x : (T.positive n).functionField) =
      (q).functionFieldAlgHom K (x : ((V).positive n).functionField) := rfl

/-- Gonality of the marked positive Igusa quotient is preserved by tame refinement. -/
theorem positive_refinement_gonality (H : Subgroup (LevelGroup p (n+1) N)) :
    gonality K ((V).jointFixed hsN n H) = gonality K (T.jointFixed hsM n (H.comap r)) :=
  (positive_refinement T hNM hN h3N n H).gonality_eq

#print axioms positiveProjection_fibre_orbit
#print axioms positiveProjection_fieldRange
#print axioms positive_refinement
#print axioms coe_positive_refinement_apply
#print axioms positive_refinement_gonality

end
end IgusaAuxiliaryOrdinary
