import IgusaSectionSevenBounds

/-! # Tame-base pullback and the quotient inequalities on marked component fields -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaDifferentPlace IgusaFullLevelUniversal IgusaPrincipalMass IgusaCountedCenters IgusaGonality
open scoped IntermediateField MatrixGroups
namespace IgusaMarkedTower.Mark
noncomputable section
universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p] [NeZero N]
    (T : Mark K p N)

/-- The subfield of the positive level pulled back from the tame modular component. -/
def baseImage (n : ℕ) : IntermediateField K (T.positive n).functionField :=
  ((T.projection n).functionFieldAlgHom K).fieldRange

def baseIsoImage (n : ℕ) : T.base.functionField ≃ₐ[K] T.baseImage n :=
  AlgEquiv.ofInjectiveField ((T.projection n).functionFieldAlgHom K)

theorem baseImage_degree (n : ℕ) : Module.finrank (T.baseImage n) (T.positive n).functionField = (p^(n+1)).totient :=
  (T.quotient n).1

theorem mem_baseImage (n : ℕ) {z : (T.positive n).functionField} :
    z ∈ T.baseImage n ↔ z ∈ Set.range (T.projection n).functionFieldMap.hom := Iff.rfl

theorem baseImage_gonality (n : ℕ) : gonality K (T.baseImage n) = gonality K T.base.functionField :=
  (T.baseIsoImage n).symm.gonality_eq

variable [DecidableEq K] (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
    (hcomp : T.ContainsPairingPoints ζ)

include hζ hcomp in
/-- The full-curve case of Theorem 7.5. Its tame hypotheses are the common component and
the indicated lower bound at level zero. The Igusa cover and its tower are the modular ones. -/
theorem full_gonality_bound (n : ℕ) (hbase : (p-1)*principalIndex N ≤ 12*(p^2+1)*gonality K T.base.functionField) :
    (p-1)*((p^(n+1)).totient*principalIndex N) ≤ 12*(p^2+1)*gonality K (T.positive n).functionField := by
  apply full_gonality_lower_bound (T.baseImage n) (T.oneVariable n) (Fact.out : p.Prime).two_le
    (T.baseImage_degree n) (by rwa [T.baseImage_gonality])
  exact fun _ _ h => (T.mem_baseImage n).mpr (T.corollary_7_4 ζ hζ hcomp n h)

include hζ hcomp in
/-- Theorem 7.5 on the invariant field of a joint level action with the paper's stated kernel. -/
theorem quotient_gonality_bound (n : ℕ) (ρ : LevelGroup p (n+1) N →* ((T.positive n).functionField ≃ₐ[K] (T.positive n).functionField))
    (H : Subgroup (LevelGroup p (n+1) N))
    (hker : (ρ.ker : Set _) = {diagonalSign p (n+1) N, 1}) (hsign : diagonalSign p (n+1) N ∈ H)
    (hbase : (p-1)*principalIndex N ≤ 12*(p^2+1)*gonality K T.base.functionField) :
    (p-1)*H.index ≤ 12*(p^2+1)*gonality K (IntermediateField.fixedField (H.map ρ)) := by
  let _ : Finite (LevelGroup p (n+1) N) := by
    let _ : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    infer_instance
  apply quotient_gonality_lower_bound (T.baseImage n) (T.oneVariable n) ρ H (kernel_le_of_diag_mem ρ H hker hsign)
    (Fact.out : p.Prime).two_le (T.baseImage_degree n) (card_kernel_of_eq_diagonalSigns T.fine ρ hker)
    (card_igusa_level_group (Fact.out : p.Prime) T.fine) (by rwa [T.baseImage_gonality])
  exact fun _ _ h => (T.mem_baseImage n).mpr (T.corollary_7_4 ζ hζ hcomp n h)

include hcomp hζ in
/-- Proposition 7.6(a) on the component assuming the tame genus and tame gonality inputs. -/
theorem proposition_7_6_a (hN : 4 ≤ N) (n : ℕ)
    (hgenus : 12 * genus K T.base.functionField + 6 * principalCuspCount N = 12 + principalIndex N)
    (hgon : 2 * gonality K T.base.functionField ≤ genus K T.base.functionField + 3) :
    gonality K (T.positive n).functionField = (p^(n+1)).totient * gonality K T.base.functionField ∧
    (5 ≤ N → ∀ z : (T.positive n).functionField,
      Module.finrank K⟮z⟯ (T.positive n).functionField = gonality K (T.positive n).functionField →
      z ∈ Set.range (T.projection n).functionFieldMap.hom) := by
  obtain ⟨hle,hlt⟩ := principal_base_gonality_bound_of_genus hN hgenus hgon
  have hc := T.count_ge_of_containment ζ hζ hcomp
  have hscale : 12*(2*((p-1)*gonality K T.base.functionField)) = (p-1)*(24*gonality K T.base.functionField) := by ring
  refine ⟨T.gonality_eq_of_mass ?_ n, fun h5 z hz => T.minimizer_descends_of_mass ?_ n hz⟩
  · exact Nat.le_of_mul_le_mul_left ((hscale.le.trans (Nat.mul_le_mul_left (p-1) hle)).trans hc) (by decide : 0 < 12)
  · have hh := Nat.mul_lt_mul_of_pos_left (hlt h5) (show 0 < p-1 by have := (Fact.out : p.Prime).one_lt; omega)
    rw [← hscale] at hh
    exact Nat.lt_of_mul_lt_mul_left (hh.trans_le hc)

end
end IgusaMarkedTower.Mark
