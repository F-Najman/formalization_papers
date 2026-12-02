import Theorem13bLocalDegree
import TauCeti.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-! # A rank criterion identifying the fixed ring of a finite algebra -/

namespace Theorem13
noncomputable section

attribute [local instance] FractionRing.liftAlgebra

variable (A B H : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
  [Group H] [Fintype H] [MulSemiringAction H B] [FaithfulSMul H B] [SMulCommClass H A B]

/-- If the finite map from an integrally closed ring has degree at most the size
of a faithful group over that ring, its image is the invariant subring. -/
theorem mem_base_of_fixed_of_rank_le (hfin : Module.finrank A B ≤ Fintype.card H)
    (b : B) (hb : ∀ h : H, h • b = b) : ∃ a : A, algebraMap A B a = b := by
  let K := FractionRing A
  let L := FractionRing B
  have : Module.IsTorsionFree A B := (Module.isTorsionFree_iff_smul_eq_zero).mpr (by
    intro r b h
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun e ↦ FaithfulSMul.algebraMap_injective A B (e.trans (map_zero _).symm)) id)
  have : FiniteDimensional K L := inferInstanceAs (FiniteDimensional (FractionRing A) (FractionRing B))
  let := IsFractionRing.mulSemiringAction H B L
  have : SMulDistribClass H B L := IsFractionRing.smulDistribClass H B L
  have : FaithfulSMul H L := IsFractionRing.faithfulSMul H B L
  have : SMulCommClass H K L := IsFractionRing.smulCommClass H A B K L
  let ρ := MulSemiringAction.toAlgAut H K L
  have hi : Function.Injective ρ := MulSemiringAction.toAlgEquiv_injective K L
  have hle : Fintype.card H ≤ Module.finrank K L := by
    let j : H → L →ₐ[K] L := fun h ↦ (ρ h).toAlgHom
    have hj : Function.Injective j := by
      intro g h e
      apply hi
      apply AlgEquiv.ext
      intro x
      exact DFunLike.congr_fun e x
    exact (Fintype.card_le_of_injective j hj).trans (AlgHom.card_le (F := K) (K := L))
  have hr : Fintype.card H = Module.finrank K L := by
    apply le_antisymm hle
    rw [IsFractionRing.finrank_eq A K B L]
    exact hfin
  have hbl : IsIntegral A (algebraMap B L b) :=
    (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B L)
  have he (h : H) : ρ h (algebraMap B L b) = algebraMap B L b := by
    change h • algebraMap B L b = algebraMap B L b
    rw [← algebraMap.coe_smul', hb h]
  obtain ⟨a, ha⟩ := mem_ring_of_integral_fixed_of_card_eq ρ hi (by simpa using hr) hbl he
  refine ⟨a, IsFractionRing.injective B L ?_⟩
  rw [← IsScalarTower.algebraMap_apply A B L, ha]


section RingMap

/-- Identify the fixed subring using an injective finite ring homomorphism
that reaches the full degree bound. -/
theorem exists_equiv_fixed_of_ringHom {A B H : Type*}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Group H] [Fintype H] [MulSemiringAction H B] [FaithfulSMul H B]
    (s : A →+* B) (hinj : Function.Injective s) (hfinite : s.Finite)
    (hfix : ∀ (h : H) (a : A), h • s a = s a)
    (hbound : @Module.finrank A B _ _ s.toAlgebra.toModule ≤ Fintype.card H) :
    ∃ e : A ≃+* FixedPoints.subring B H, ∀ a, (e a : B) = s a := by
  let := s.toAlgebra
  have : Module.Finite A B := hfinite
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : SMulCommClass H A B := ⟨fun h a b ↦ by
    change h • (s a * b) = s a * (h • b)
    rw [smul_mul', hfix]⟩
  let w := s.codRestrict (FixedPoints.subring B H) fun x ↦ FixedPoints.mem_subring.mpr fun h ↦ hfix h x
  have hw : Function.Bijective w := by
    refine ⟨fun a b e ↦ hinj (congrArg Subtype.val e), ?_⟩
    intro b
    obtain ⟨a, ha⟩ := mem_base_of_fixed_of_rank_le A B H hbound (b : B)
      (FixedPoints.mem_subring.mp b.property)
    exact ⟨a, Subtype.ext ha⟩
  exact ⟨RingEquiv.ofBijective w hw, fun _ ↦ rfl⟩

end RingMap

#print axioms mem_base_of_fixed_of_rank_le
#print axioms exists_equiv_fixed_of_ringHom
end
end Theorem13
