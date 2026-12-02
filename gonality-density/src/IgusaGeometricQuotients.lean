import IgusaMarkedJointAction

/-! # The quotient inequalities for the geometric joint level action -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaFullLevelUniversal IgusaPrincipalMass IgusaGonality IgusaMarkedTower
open scoped MatrixGroups IntermediateField
namespace IgusaMarkedTower.Mark
noncomputable section
universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
    (T : Mark K p N)

/-- The invariant field for the joint changes of the tame marking and the Igusa generator. -/
def jointFixed (hs : T.Stable) (n : ℕ) (H : Subgroup (LevelGroup p (n+1) N)) :=
  IntermediateField.fixedField (H.map (T.jointFieldAction hs n))

omit [Fact p.Prime] [CharP K p] in
/-- The weaker containment of all supersingular marks of the chosen pairing already
ensures stability under the tame determinant-one group. -/
theorem stable_of_pairing [DecidableEq K] (ζ : Additive (rootsOfUnity N K))
    (hmark : fullLevelWeilPairing T.model.equation N T.tame T.marking = ζ)
    (hc : T.ContainsPairingPoints ζ) : T.Stable := by
  apply stabilizesComponent_of_pairing T.tame T.fine T.model.equation T.marking
  intro γ hγ
  exact hc ⟨classifyFullLevel γ, T.model, ⟨γ,hγ.trans hmark⟩, rfl⟩

/-- Theorem 7.5 at positive Igusa level for the actual joint action. The component
containment and the tame lower bound are the two geometric inputs. -/
theorem theorem_7_5 [DecidableEq K] (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
    (hmark : fullLevelWeilPairing T.model.equation N T.tame T.marking = ζ)
    (hc : T.ContainsPairingPoints ζ) (n : ℕ) (H : Subgroup (LevelGroup p (n+1) N))
    (hH : diagonalSign p (n+1) N ∈ H) (hbase : (p-1)*principalIndex N ≤ 12*(p^2+1)*gonality K T.base.functionField) :
    (p-1)*H.index ≤ 12*(p^2+1)*gonality K (T.jointFixed (T.stable_of_pairing ζ hmark hc) n H) :=
  T.joint_quotient_lower n _ (T.jointFieldAction_sign _ n) H hH (T.full_gonality_bound ζ hζ hc n hbase)

/-- Proposition 7.6(b) on the same geometric fixed fields as Theorem 7.5. -/
theorem proposition_7_6_b [DecidableEq K] (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
    (hmark : fullLevelWeilPairing T.model.equation N T.tame T.marking = ζ)
    (hc : T.ContainsPairingPoints ζ) (hN : 4 ≤ N) (n : ℕ) (H : Subgroup (LevelGroup p (n+1) N))
    (hH : diagonalSign p (n+1) N ∈ H)
    (hg : 12*genus K T.base.functionField + 6*principalCuspCount N = 12 + principalIndex N)
    (hgon : 2*gonality K T.base.functionField ≤ genus K T.base.functionField + 3) :
    gonality K T.base.functionField * H.index ≤ principalIndex N * gonality K (T.jointFixed (T.stable_of_pairing ζ hmark hc) n H) :=
  T.joint_proposition_7_6_b n _ (T.jointFieldAction_sign _ n) H hH (T.proposition_7_6_a ζ hζ hc hN n hg hgon).1

/-- Theorem 7.5 for every subgroup containing the sign at tame level three and every
positive Igusa level. Both Hesse components satisfy the bound. -/
theorem levelThree_theorem_7_5 {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (M : Mark k p 3) (n : ℕ) (H : Subgroup (LevelGroup p (n+1) 3)) (hH : diagonalSign p (n+1) 3 ∈ H) :
    (p-1)*H.index ≤ 12*(p^2+1)*gonality k (M.jointFixed M.levelThreeStable n H) :=
  M.joint_quotient_lower n _ (M.jointFieldAction_sign _ n) H hH (IgusaLevelThreeGonality.full_gonality_bound M n)

/-- At tame level three the Hesse mass strengthens the bound to one twenty-fourth of
the group index, uniformly in the characteristic. -/
theorem levelThree_index_le (M : Mark K p 3) (n : ℕ) (H : Subgroup (LevelGroup p (n+1) 3))
    (hH : diagonalSign p (n+1) 3 ∈ H) (hs : M.Stable)
    (hlower : (p^(n+1)).totient ≤ 2*gonality K (M.positive n).functionField) :
    H.index ≤ 24*gonality K (M.jointFixed hs n H) := by
  apply (one_mul H.index).ge.trans
  apply M.joint_quotient_lower n _ (M.jointFieldAction_sign hs n) H hH
  rw [one_mul, IgusaLevelThreeBinary.principalIndex_three, mul_comm _ 12]
  simpa only [← mul_assoc, Nat.reduceMul] using Nat.mul_le_mul_left 12 hlower

theorem levelThree_uniform_bound {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (M : Mark k p 3) (n : ℕ) (H : Subgroup (LevelGroup p (n+1) 3)) (hH : diagonalSign p (n+1) 3 ∈ H) :
    H.index ≤ 24*gonality k (M.jointFixed M.levelThreeStable n H) :=
  levelThree_index_le M n H hH M.levelThreeStable (IgusaLevelThreeGonality.totient_le_twice_gonality M n)

/-- At p=2 the rational base attains the full gonality, and the factor improves to twelve. -/
theorem binary_three_uniform_bound {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    (M : Mark k 2 3) (n : ℕ) (H : Subgroup (LevelGroup 2 (n+1) 3)) (hH : diagonalSign 2 (n+1) 3 ∈ H) :
    H.index ≤ 12*gonality k (M.jointFixed M.levelThreeStable n H) := by
  have H' := M.joint_proposition_7_6_b n _ (M.jointFieldAction_sign M.levelThreeStable n) H hH
  rw [IgusaLevelThreeGonality.gonality_base, mul_one, one_mul, IgusaLevelThreeBinary.principalIndex_three,
    IgusaLevelThreeGonality.binary_gonality, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos n)] at H'
  exact H' (by simp)


end
end IgusaMarkedTower.Mark
