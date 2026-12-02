import IgusaBinaryPureGonality
import IgusaDescendedActionKernel
import IgusaSchweizer

/-! # Reduction of the strict pure Igusa bound to the full sign quotient -/
open AlgebraicGeometry TauCeti IgusaGonality IgusaMarkedTower IgusaAllTame IgusaAuxiliaryCurve
open scoped MatrixGroups IntermediateField

namespace IgusaPoonen
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {p e : ℕ} [Fact p.Prime]

/-- At retained level one the whole finite group consists of the Igusa units. -/
theorem pure_card_levelGroup (p e : ℕ) [Fact p.Prime] :
    Nat.card (LevelGroup p e 1) = (p^e).totient := by
  let : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let : Subsingleton SL(2, ZMod 1) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  rw [Nat.card_prod, show Nat.card SL(2,ZMod 1) = 1 from Nat.card_unique, mul_one,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

omit [Fact p.Prime] in
private theorem pure_sign_ne_one (h : 2 < p^e) : diagonalSign p e 1 ≠ 1 := by
  intro he
  have hn : (-1 : ZMod (p^e)) = 1 := by
    simpa using congrArg (fun x : LevelGroup p e 1 => (x.1 : ZMod (p^e))) he
  rcases ZMod.neg_one_eq_one_iff.mp hn with h | h <;> omega

variable (K : Type) [Field K] [IsAlgClosed K] [CharP K p]

/-- Geometric gonality of a proper quotient of the pure Igusa curve. -/
def pureQuotientGonality (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ)
    (H : Subgroup (LevelGroup p e 1)) :=
  gonality K (modularQuotient K p 1 (by decide)
    (Nat.not_dvd_of_pos_of_lt (by decide) (Fact.out : p.Prime).one_lt) e H).toScheme.functionField

private theorem fixed_signs_gonality {k L G : Type} [Field k] [Field L] [Algebra k L] [Group G]
    (ρ : G →* (L ≃ₐ[k] L)) : gonality k (IntermediateField.fixedField (ρ.ker.map ρ)) = gonality k L := by
  have he : IntermediateField.fixedField (ρ.ker.map ρ) = ⊤ := by
    rw [Subgroup.map_ker_self, IntermediateField.fixedField_bot]
  exact ((IntermediateField.equivOfEq he).trans IntermediateField.topEquiv).gonality_eq

/-- The normalized gonality can only increase when passing from the sign quotient
to a further pure-level quotient. -/
theorem pure_quotient_ratio (n : ℕ) (hpow : 2 < p^(n+1))
    (H : Subgroup (LevelGroup p (n+1) 1)) (hH : diagonalSign p (n+1) 1 ∈ H) :
    H.index * IgusaSchweizer.pureGonality K p (n+1) ≤
      (signs p (n+1) 1).index * pureQuotientGonality K p (n+1) H := by
  have ht := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) (Fact.out : p.Prime).one_lt
  let : NeZero (presentationLevel p 1) := ⟨by have := four_le_presentationLevel_of_small (p := p) (by decide : 1 ≤ 2); omega⟩
  let T : Mark K p (presentationLevel p 1) := presentationMark K p 1 (by decide) ht
  let hNM : 1 ∣ presentationLevel p 1 := one_dvd _
  let L := T.auxiliaryPositiveField hNM n
  let ρ : LevelGroup p (n+1) 1 →* (L ≃ₐ[K] L) := T.auxiliaryPositiveAction hNM n
  have heq (J : Subgroup (LevelGroup p (n+1) 1)) :
      pureQuotientGonality K p (n+1) J = gonality K (IntermediateField.fixedField (J.map ρ)) :=
    by
      change gonality K (quotientCurve T hNM (n+1) J).toScheme.functionField = _
      exact (quotientCurveFunctionField T hNM (n+1) J).gonality_eq.trans
        (T.auxiliaryPositiveFixedEquiv hNM n J).gonality_eq.symm
  have hker : ρ.ker = signs p (n+1) 1 := IgusaAuxiliaryFixedField.auxiliaryPositiveAction_kernel T hNM n
  have hgon := heq (signs p (n+1) 1)
  have he : gonality K (IntermediateField.fixedField ((signs p (n+1) 1).map ρ)) = gonality K L := by
    rw [← hker]; exact fixed_signs_gonality ρ
  have hsize := (pure_card_levelGroup p (n+1)).trans (IgusaSchweizer.twice_pureSigns_index hpow).symm
  have hmem : diagonalSign p (n+1) 1 ∈ ρ.ker := (by rw [hker]; exact Subgroup.mem_zpowers _)
  have hdeg := quotient_degree_index_le ρ H hH (MonoidHom.mem_ker.mp hmem) (pure_sign_ne_one hpow) hsize
  have hF : IsFunctionField K L := by
    let G := (tameReduction p (n+1) hNM).ker
    let A := G.map (T.jointFieldAction (Theorem12.tameComponent_stable T) n)
    let : Finite A := Finite.of_surjective _ ((T.jointFieldAction _ n).subgroupMap_surjective G)
    change IsFunctionField K (IntermediateField.fixedField A)
    exact (T.oneVariable n).of_isAlgebraic_top
  change H.index * pureQuotientGonality K p (n+1) (signs p (n+1) 1) ≤ _
  rw [hgon,he,heq H]
  have hb := gonality_le_fixedField_degree_mul hF ρ H
  calc
    _ ≤ H.index * (Module.finrank (IntermediateField.fixedField (H.map ρ)) L *
          gonality K (IntermediateField.fixedField (H.map ρ))) := Nat.mul_le_mul_left _ hb
    _ = (Module.finrank (IntermediateField.fixedField (H.map ρ)) L * H.index) * _ := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hdeg

/-- A strict lower bound on the sign quotient passes to every sign-containing H. -/
theorem pure_bound_of_sign_bound (n : ℕ) (hpow : 2 < p^(n+1))
    (hfull : (signs p (n+1) 1).index < 12 * IgusaSchweizer.pureGonality K p (n+1))
    (H : Subgroup (LevelGroup p (n+1) 1)) (hH : diagonalSign p (n+1) 1 ∈ H) :
    H.index < 12 * pureQuotientGonality K p (n+1) H := by
  have hb := pure_quotient_ratio K n hpow H hH
  have hh := Nat.mul_lt_mul_of_pos_right hfull H.index_pos
  by_contra! h
  have hh' := Nat.mul_le_mul_left (signs p (n+1) 1).index h
  nlinarith

#print axioms pure_quotient_ratio
#print axioms pure_bound_of_sign_bound
end
end IgusaPoonen
