import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.AdjoinRoot

/-! # The finite-rank consequence of a distinguished relation -/

open PowerSeries IsLocalRing
open scoped PowerSeries
namespace Theorem13
noncomputable section

variable {A : Type*} [CommRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A] {g : A⟦X⟧}

/-- A formal power series quotient by a distinguished relation is free with
rank given by the order of the relation on the special fibre. -/
def weierstrassQuotientBasis (hg : g.map (residue A) ≠ 0) :
    Module.Basis (Fin (g.map (residue A)).order.toNat) A (A⟦X⟧ ⧸ Ideal.span {g}) := by
  let h := isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hg
  let b := AdjoinRoot.powerBasisAux' h.isDistinguishedAt.monic
  change Module.Basis _ A _
  rw [← h.natDegree_eq_toNat_order_map]
  exact b.map h.algEquivQuotient.toLinearEquiv

/-- A surjective algebra evaluation that kills the relation gives a finite
algebra with rank at most the order of the relation. -/
theorem finite_rank_of_weierstrass_relation
    {B : Type*} [CommRing B] [Algebra A B] (φ : A⟦X⟧ →ₐ[A] B)
    (hφ : Function.Surjective φ) (hφg : φ g = 0) (hg : g.map (residue A) ≠ 0) :
    Module.Finite A B ∧ Module.finrank A B ≤ (g.map (residue A)).order.toNat := by
  let Q := A⟦X⟧ ⧸ Ideal.span {g}
  let ψ : Q →ₐ[A] B :=
    { Ideal.Quotient.lift _ φ.toRingHom (by
        change Ideal.span {g} ≤ RingHom.ker φ.toRingHom
        rw [Ideal.span_singleton_le_iff_mem]
        exact hφg) with
      commutes' := fun a ↦ φ.commutes a }
  have hψ : Function.Surjective ψ := by
    intro b
    obtain ⟨x, rfl⟩ := hφ b
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  let b := weierstrassQuotientBasis hg
  have : Module.Finite A Q := Module.Finite.of_basis b
  refine ⟨Module.Finite.of_surjective ψ.toLinearMap hψ, ?_⟩
  calc
    Module.finrank A B ≤ Module.finrank A Q :=
      LinearMap.finrank_le_finrank_of_surjective (f := ψ.toLinearMap) hψ
    _ = _ := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

#print axioms weierstrassQuotientBasis
#print axioms finite_rank_of_weierstrass_relation

end
end Theorem13
