import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Field-valued points in the range of a preimmersion

A section of a scheme morphism is a preimmersion. A field-valued point
whose image belongs to the range of a preimmersion factors through it.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Scheme

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Every section of a morphism of schemes is a preimmersion. -/
theorem isPreimmersion_of_section {S X : Scheme.{u}} (q : X ⟶ S) (s : S ⟶ X)
    (hs : s ≫ q = 𝟙 S) : IsPreimmersion s := by
  have hleft : Function.LeftInverse q s := fun x ↦
    congrArg (fun a : S ⟶ S ↦ a x) hs
  have : SurjectiveOnStalks (s ≫ q) := hs.symm ▸ inferInstanceAs (SurjectiveOnStalks (𝟙 S))
  have : SurjectiveOnStalks s := SurjectiveOnStalks.of_comp s q
  exact ⟨hleft.isEmbedding q.continuous s.continuous⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- A field-valued point factors through a preimmersion if its image is
in the topological range. -/
theorem exists_comp_eq_of_mem_range_preimmersion {K : Type u} [Field K] {X Y : Scheme.{u}}
    (s : X ⟶ Y) [IsPreimmersion s] (a : Spec (.of K) ⟶ Y)
    (ha : a (default : Spec (.of K)) ∈ Set.range s) :
    ∃ t : Spec (.of K) ⟶ X, t ≫ s = a := by
  let Z := pullback s a
  let q : Z ⟶ Spec (.of K) := pullback.snd s a
  have hq : Surjective q := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := ha
    have hy' : s y = a x := hy.trans (congrArg a (Subsingleton.elim _ _))
    obtain ⟨z, _, hzx⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback s a) y x hy'
    exact ⟨z, hzx⟩
  have hclosed : IsClosed (Set.range q) := by rw [hq.surj.range_eq]; exact isClosed_univ
  have : IsPreimmersion q := inferInstanceAs (IsPreimmersion (pullback.snd s a))
  have : IsClosedImmersion q := IsClosedImmersion.of_isPreimmersion q hclosed
  have : IsIso q := isIso_of_isClosedImmersion_of_surjective q
  refine ⟨inv q ≫ pullback.fst s a, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

#print axioms isPreimmersion_of_section
#print axioms exists_comp_eq_of_mem_range_preimmersion

end GonalityDensity
