import TauCeti.RingTheory.Invariant.AdicCompletion
import Mathlib.Algebra.Ring.Action.End

/-! # The completed local ring of a finite invariant quotient -/

open TauCeti
open scoped Pointwise

namespace Theorem13
noncomputable section

variable {A S G : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G A S]

private theorem stabilizer_map_eq (m : Ideal S) (g : MulAction.stabilizer G m) :
    m.map (MulSemiringAction.toAlgEquiv A S g.val) = m := g.property

private def stabilizerCompletionEquiv (m : Ideal S) (g : MulAction.stabilizer G m) :
    AdicCompletion m S ≃ₐ[A] AdicCompletion m S :=
  AdicCompletion.congrₐ (MulSemiringAction.toAlgEquiv A S g.val) (stabilizer_map_eq m g)

/-- The decomposition group acts on the completion at the ideal it stabilizes. -/
def stabilizerCompletionAut (m : Ideal S) :
    MulAction.stabilizer G m →* RingAut (AdicCompletion m S) where
  toFun g := (stabilizerCompletionEquiv (A := A) m g).toRingEquiv
  map_one' := by
    apply RingEquiv.ext
    intro x
    have h : MulSemiringAction.toAlgEquiv A S ((1 : MulAction.stabilizer G m) : G) =
        AlgEquiv.refl := (MulSemiringAction.toAlgAut G A S).map_one
    change AdicCompletion.congrₐ (MulSemiringAction.toAlgEquiv A S ((1 : MulAction.stabilizer G m) : G))
      (stabilizer_map_eq m 1) x = x
    simp only [h, AdicCompletion.congrₐ_refl] <;> rfl
  map_mul' g h := by
    apply RingEquiv.ext
    intro x
    change AdicCompletion.congrₐ (MulSemiringAction.toAlgEquiv A S (g.val * h.val))
      (stabilizer_map_eq m (g * h)) x =
      AdicCompletion.congrₐ (MulSemiringAction.toAlgEquiv A S g.val)
        (stabilizer_map_eq m g)
        (AdicCompletion.congrₐ (MulSemiringAction.toAlgEquiv A S h.val) (stabilizer_map_eq m h) x)
    rw [AdicCompletion.congrₐ_congrₐ]
    have hcomp : MulSemiringAction.toAlgEquiv A S (g.val * h.val) =
        (MulSemiringAction.toAlgEquiv A S h.val).trans (MulSemiringAction.toAlgEquiv A S g.val) :=
      (MulSemiringAction.toAlgAut G A S).map_mul _ _
    simp only [hcomp]

/-- The induced action on the completion at an upstairs maximal ideal. -/
abbrev stabilizerCompletionAction (m : Ideal S) :
    MulSemiringAction (MulAction.stabilizer G m) (AdicCompletion m S) :=
  MulSemiringAction.compHom (AdicCompletion m S) (stabilizerCompletionAut (A := A) m)

variable (p : Ideal A) (m : Ideal S) [m.IsMaximal] [m.LiesOver p]
  [Finite G] [FaithfulSMul A S] [IsNoetherianRing A] [Module.Finite A S]
  [Algebra.IsInvariant A S G]

/-- The canonical inclusion of the completed invariant ring in the upstairs completion. -/
abbrev invariantCompletionMap : AdicCompletion p A →ₐ[A] AdicCompletion m S :=
  AdicCompletion.mapₐ (Algebra.ofId A S)
    (fun a ha ↦ Ideal.mem_comap.mpr ((m.mem_of_liesOver p a).mp ha))

/-- The completion at the downstairs point is the fixed ring of the upstairs completed
local ring under the stabilizer of the chosen point. -/
def completionInvariantEquiv :
    letI := stabilizerCompletionAction (A := A) (G := G) m
    AdicCompletion p A ≃+* FixedPoints.subring (AdicCompletion m S) (MulAction.stabilizer G m) := by
  letI := stabilizerCompletionAction (A := A) (G := G) m
  have hp : p ≤ m.comap (Algebra.ofId A S) :=
    fun a ha ↦ Ideal.mem_comap.mpr ((m.mem_of_liesOver p a).mp ha)
  let f := AdicCompletion.mapₐ (Algebra.ofId A S) hp
  have hr (z : AdicCompletion m S) : z ∈ Set.range f ↔
      z ∈ FixedPoints.subring (AdicCompletion m S) (MulAction.stabilizer G m) := by
    rw [Algebra.IsInvariant.mem_range_mapₐ_ofId_iff_of_isMaximal (G := G) p m hp,
      FixedPoints.mem_subring]
    exact ⟨fun h g ↦ h g.val g.property, fun h g hg ↦ h ⟨g, hg⟩⟩
  let ff := f.toRingHom.codRestrict _ (fun x ↦ (hr (f x)).mp ⟨x, rfl⟩)
  refine RingEquiv.ofBijective ff ⟨?_, ?_⟩
  · intro x y he
    apply Algebra.IsInvariant.mapₐ_ofId_injective_of_isMaximal G p m hp
    exact congrArg Subtype.val he
  · intro z
    obtain ⟨x, hx⟩ := (hr (z : AdicCompletion m S)).mpr z.property
    exact ⟨x, Subtype.ext hx⟩

@[simp] theorem completionInvariantEquiv_val (a : AdicCompletion p A) :
    letI := stabilizerCompletionAction (A := A) (G := G) m
    ((completionInvariantEquiv (G := G) p m a :
      FixedPoints.subring (AdicCompletion m S) (MulAction.stabilizer G m)) : AdicCompletion m S) =
      invariantCompletionMap p m a := rfl

/-- The completion comparison preserves the original coefficient map. -/
@[simp] theorem completionInvariantEquiv_of (a : A) :
    letI := stabilizerCompletionAction (A := A) (G := G) m
    ((completionInvariantEquiv (G := G) p m (AdicCompletion.of p A a) :
      FixedPoints.subring (AdicCompletion m S) (MulAction.stabilizer G m)) : AdicCompletion m S) =
      AdicCompletion.of m S (algebraMap A S a) := by
  change AdicCompletion.mapₐ (Algebra.ofId A S) _ (AdicCompletion.of p A a) = _
  rw [AdicCompletion.mapₐ_of]
  rfl

#print axioms completionInvariantEquiv

end
end Theorem13
