import IgusaArithmeticClosedImage
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Transfer of the adelic index along a change of Tate bases -/
open scoped PadicInt MatrixGroups
namespace IgusaArithmetic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev FullAdelicTarget (p : ℕ) [Fact p.Prime] :=
  ℤ_[p]ˣ × (∀ q : {q : Nat.Primes // (q : ℕ) ≠ p}, GL (Fin 2) ℤ_[(q.val : ℕ)])

private def conjugateSL {R : Type} [CommRing R] (A : GL (Fin 2) R) : SL(2,R) ≃* SL(2,R) :=
  Matrix.SpecialLinearGroup.toGLKerEquiv.trans
    ((MulAut.conjNormal A).trans Matrix.SpecialLinearGroup.toGLKerEquiv.symm)

private theorem toGL_conjugateSL {R : Type} [CommRing R] (A : GL (Fin 2) R) (x : SL(2,R)) :
    Matrix.SpecialLinearGroup.toGL (conjugateSL A x) =
      A * Matrix.SpecialLinearGroup.toGL x * A⁻¹ :=
  congrArg Subtype.val (Matrix.SpecialLinearGroup.toGLKerEquiv.apply_symm_apply _)

/-- Conjugating the prime-to-p matrices by arbitrary choices of Tate basis
defines an automorphism of the determinant-one adelic group. -/
def adelicTameConjugation
    (A : ∀ q : IgusaAdelic.PrimeAway p, GL (Fin 2) ℤ_[q.val]) : IgusaAdelic.S p ≃* IgusaAdelic.S p where
  toFun x := (x.1,fun q => conjugateSL (A q) (x.2 q))
  invFun x := (x.1,fun q => (conjugateSL (A q)).symm (x.2 q))
  left_inv _ := Prod.ext rfl (funext fun q => (conjugateSL (A q)).symm_apply_apply _)
  right_inv _ := Prod.ext rfl (funext fun q => (conjugateSL (A q)).apply_symm_apply _)
  map_mul' _ _ := Prod.ext rfl (funext fun _ => map_mul _ _ _)

/-- If each geometric automorphism has an arithmetic lift with the same wild
scalar and simultaneously conjugate tame matrices, its index bound lifts to
the intersection of the arithmetic image with S. -/
theorem arithmetic_intersection_bound_of_geometric_lifts {Γ Δ : Type*} [Group Γ] [Group Δ]
    (ρ : Γ →* IgusaAdelic.S p) (η : Δ →* FullAdelicTarget p) {B : ℕ}
    (hi : ρ.range.FiniteIndex) (hb : ρ.range.index ≤ B)
    (A : ∀ q : IgusaAdelic.PrimeAway p, GL (Fin 2) ℤ_[q.val])
    (hlift : ∀ σ, ∃ τ, (η τ).1 = (ρ σ).1 ∧ ∀ q : IgusaAdelic.PrimeAway p,
      (η τ).2 ⟨⟨q.val,q.property.1⟩,q.property.2⟩ =
        A q * Matrix.SpecialLinearGroup.toGL ((ρ σ).2 q) * (A q)⁻¹) :
    (η.range.comap (adelicInclusion p)).FiniteIndex ∧ (η.range.comap (adelicInclusion p)).index ≤ B := by
  let c := adelicTameConjugation A
  have hle : ρ.range.map c.toMonoidHom ≤ η.range.comap (adelicInclusion p) := by
    rintro _ ⟨_,⟨σ,rfl⟩,rfl⟩
    obtain ⟨τ,hw,ht⟩ := hlift σ
    refine ⟨τ,Prod.ext hw (funext fun q => ?_)⟩
    let i : IgusaAdelic.PrimeAway p := ⟨q.val.val,q.val.property,q.property⟩
    exact (ht i).trans (toGL_conjugateSL (A i) _).symm
  have he : (ρ.range.map c.toMonoidHom).index = ρ.range.index := Subgroup.index_map_of_bijective (f := c.toMonoidHom) c.bijective ρ.range
  let _ : (ρ.range.map c.toMonoidHom).FiniteIndex := Subgroup.FiniteIndex.map_of_surjective ρ.range c.surjective
  exact ⟨Subgroup.finiteIndex_of_le hle, (Subgroup.index_antitone hle).trans (he.le.trans hb)⟩

#print axioms arithmetic_intersection_bound_of_geometric_lifts
end
end IgusaArithmetic
