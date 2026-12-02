import IgusaArithmeticAdelicBound
import IgusaAdelicContinuity
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.SeparableClosure
import TauCeti.FieldTheory.FunctionField.Gonality.Extension

/-! # Closedness of the arithmetic adelic image -/
open TauCeti
open scoped MatrixGroups PadicInt
namespace IgusaArithmetic
noncomputable section
variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L] [IsSepClosed L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [IsGalois F L]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]
variable (E : WeierstrassCurve F) [E.IsElliptic] (hE : Transcendental k E.j)

omit [CharP k p] in
/-- The absolute Galois image is closed in the adelic group with its product topology. -/
theorem geometricAdelicAction_range_isClosed :
    IsClosed ((geometricAdelicAction (L := L) E (p := p) hE).range : Set (IgusaAdelic.S p)) :=
  (isCompact_range (geometricAdelicAction_continuous (L := L) E (p := p) hE)).isClosed

/-- The arithmetic bound over algebraically closed constants follows from
the finite-level marking comparison alone. -/
theorem geometricAdelicAction_index_bound_of_finite_orbits
    (hF : IsFunctionField k F) {d : ℕ} (hd : gonality k F ≤ d)
    (hmark : HasAdelicMarkingOrbits (L := L) (p := p) E hE) :
    (geometricAdelicAction (L := L) E (p := p) hE).range.FiniteIndex ∧
    (geometricAdelicAction (L := L) E (p := p) hE).range.index ≤ (24*(p^2+1)*d)/(p-1) :=
  geometricAdelicAction_index_bound_of_marking_orbits E hE (geometricAdelicAction_range_isClosed E hE)
    hF hd hmark

/-- Include the geometric determinant-one group in the full arithmetic target. -/
def adelicInclusion (p : ℕ) [Fact p.Prime] : IgusaAdelic.S p →*
    (ℤ_[p]ˣ × (∀ q : {q : Nat.Primes // (q : ℕ) ≠ p}, GL (Fin 2) ℤ_[(q.val : ℕ)])) where
  toFun x := (x.1, fun q => Matrix.SpecialLinearGroup.toGL (x.2 ⟨q.val.val,q.val.property,q.property⟩))
  map_one' := Prod.ext rfl (funext fun _ => map_one _)
  map_mul' _ _ := Prod.ext rfl (funext fun _ => map_mul _ _ _)

theorem adelicInclusion_injective : Function.Injective (adelicInclusion p) := by
  intro x y he
  have h₁ := congrArg Prod.fst he
  refine Prod.ext h₁ (funext fun q => Matrix.SpecialLinearGroup.toGL_injective ?_)
  have h₂ := congrArg Prod.snd he
  exact congrFun h₂ ⟨⟨q.val,q.property.1⟩,q.property.2⟩

omit [CharP k p] [IsGalois F L] in
theorem arithmeticAdelicAction_eq_comp_geometric :
    arithmeticAdelicAction (L := L) E (p := p) hE =
      (adelicInclusion p).comp (geometricAdelicAction (L := L) E (p := p) hE) := by
  ext1 σ
  exact Prod.ext rfl (funext fun q => (toGL_tamePadicSLAction (k := k) E q.val.val _ σ).symm)

omit [CharP k p] [IsGalois F L] in
theorem arithmeticAdelic_intersection_eq_geometric :
    (arithmeticAdelicAction (L := L) E (p := p) hE).range.comap (adelicInclusion p) =
      (geometricAdelicAction (L := L) E (p := p) hE).range := by
  rw [arithmeticAdelicAction_eq_comp_geometric, MonoidHom.range_comp,
    Subgroup.comap_map_eq_self_of_injective (adelicInclusion_injective (p := p))]

/-- The geometric-constant case of the paper's intersection bound with the
degree of the given extension of k(t) and the finite-level orbit hypothesis. -/
theorem arithmeticAdelic_intersection_index_of_finite_orbits
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    {d : ℕ} (hd : Module.finrank (RatFunc k) F ≤ d)
    (hmark : HasAdelicMarkingOrbits (L := L) (p := p) E hE) :
    let I := (arithmeticAdelicAction (L := L) E (p := p) hE).range.comap (adelicInclusion p)
    I.FiniteIndex ∧ I.index ≤ (24*(p^2+1)*d)/(p-1) := by
  dsimp only
  rw [arithmeticAdelic_intersection_eq_geometric]
  have hRat : IsFunctionField k (RatFunc k) := isFunctionField_iff_functionField.mpr inferInstance
  have hg := gonality_le_finrank_mul_gonality (F' := F) hRat
  rw [gonality_ratFunc, mul_one] at hg
  exact geometricAdelicAction_index_bound_of_finite_orbits E hE hRat.finite_extension (hg.trans hd) hmark

#print axioms arithmeticAdelic_intersection_eq_geometric
#print axioms arithmeticAdelic_intersection_index_of_finite_orbits
#print axioms geometricAdelicAction_range_isClosed
#print axioms geometricAdelicAction_index_bound_of_finite_orbits
end
end IgusaArithmetic
