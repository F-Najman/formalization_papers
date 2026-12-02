import IgusaPrincipalMassDeuring
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX

/-!
# Legendre-fibre automorphism weights

Away from characteristics two and three the two exceptional geometric
automorphism orders are six at `j = 0` and four at `j = 1728`.
-/

open WeierstrassCurve Polynomial

namespace IgusaPrincipalMass

noncomputable section

variable {K : Type*} [Field K]

private def shortModel (a b : K) : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩

private theorem fixes_shortModel_iff (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0)
    (a b : K) (C : VariableChange K) :
    C • shortModel a b = shortModel a b ↔
      C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧
        ((C.u : K) ^ 4 = 1 ∨ a = 0) ∧ ((C.u : K) ^ 6 = 1 ∨ b = 0) := by
  have inv_pow_one (n : ℕ) :
      (((C.u⁻¹ : Kˣ) : K) ^ n = 1) ↔ ((C.u : K) ^ n = 1) := by
    rw [Units.val_inv_eq_inv_val, inv_pow, inv_eq_one]
  constructor
  · intro h
    obtain ⟨h₁, h₂', h₃', h₄, h₆⟩ := WeierstrassCurve.ext_iff.mp h
    have hs : C.s = 0 := by
      simpa [shortModel, variableChange_a₁, h₂, Units.ne_zero] using h₁
    have hr : C.r = 0 := by
      simpa [shortModel, variableChange_a₂, hs, h₃, Units.ne_zero] using h₂'
    have ht : C.t = 0 := by
      simpa [shortModel, variableChange_a₃, hs, hr, h₂, Units.ne_zero] using h₃'
    refine ⟨hr, hs, ht, ?_, ?_⟩
    · by_cases ha : a = 0
      · exact Or.inr ha
      · left
        apply (inv_pow_one 4).mp
        apply (mul_eq_right₀ ha).mp
        simpa [shortModel, variableChange_a₄, hr, hs, ht] using h₄
    · by_cases hb : b = 0
      · exact Or.inr hb
      · left
        apply (inv_pow_one 6).mp
        apply (mul_eq_right₀ hb).mp
        simpa [shortModel, variableChange_a₆, hr, ht] using h₆
  · rintro ⟨hr, hs, ht, h₄, h₆⟩
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [shortModel, variableChange_a₁, hs]
    · simp [shortModel, variableChange_a₂, hr, hs]
    · simp [shortModel, variableChange_a₃, hr, ht]
    · rcases h₄ with h₄ | rfl
      · simp [shortModel, variableChange_a₄, hr, hs, ht, h₄]
      · simp [shortModel, variableChange_a₄, hr, hs, ht]
    · rcases h₆ with h₆ | rfl
      · simp [shortModel, variableChange_a₆, hr, ht, h₆]
      · simp [shortModel, variableChange_a₆, hr, ht]

private def shortAutEquiv (a b : K) (d : ℕ) (hd : d ≠ 0)
    (hfix : ∀ C : VariableChange K, C • shortModel a b = shortModel a b ↔
      C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ (C.u : K) ^ d = 1) :
    (shortModel a b).autGroup ≃ {u : K // u ^ d = 1} where
  toFun g := ⟨g.val.u, ((hfix g.val).mp g.property).2.2.2⟩
  invFun u :=
    let hu : u.val ≠ 0 := by
      intro h
      have hh := u.property
      rw [h, zero_pow hd] at hh
      exact zero_ne_one hh
    ⟨⟨Units.mk0 u.val hu, 0, 0, 0⟩, (hfix _).mpr ⟨rfl, rfl, rfl, u.property⟩⟩
  left_inv g := by
    obtain ⟨hr, hs, ht, _⟩ := (hfix g.val).mp g.property
    apply Subtype.ext
    exact VariableChange.ext (Units.ext rfl) hr.symm hs.symm ht.symm
  right_inv _ := rfl

private theorem card_rootsOfOne [IsAlgClosed K] {d : ℕ} (hd : (d : K) ≠ 0) :
    Nat.card {u : K // u ^ d = 1} = d := by
  let f : K[X] := X ^ d - C 1
  let e : {u : K // u ^ d = 1} ≃ {u : K // f.eval u = 0} :=
    Equiv.subtypeEquivRight fun u ↦ by simp [f, sub_eq_zero]
  rw [Nat.card_congr e, card_evalRoots_of_separable f (separable_X_pow_sub_C 1 hd one_ne_zero)]
  exact natDegree_X_pow_sub_C (1 : K)

private theorem shortModel_zero_one_isElliptic (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    (shortModel (0 : K) 1).IsElliptic := by
  rw [isElliptic_iff]
  have h : (shortModel (0 : K) 1).Δ = -(2 : K) ^ 4 * (3 : K) ^ 3 := by
    simp [shortModel, Δ, b₂, b₄, b₆, b₈]
    ring
  exact h ▸ IsUnit.mk0 _ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h₂)) (pow_ne_zero _ h₃))

private theorem shortModel_negOne_zero_isElliptic (h₂ : (2 : K) ≠ 0) :
    (shortModel (-1 : K) 0).IsElliptic := by
  let : NeZero (2 : K) := ⟨h₂⟩
  exact inferInstanceAs (TauCeti.CurveX3SubX.curve K).IsElliptic

/-- Two models with equal `j` over an algebraically closed field have automorphism groups of
the same cardinality. -/
theorem card_autGroup_eq_of_j_eq [IsAlgClosed K] {W V : WeierstrassCurve K}
    [W.IsElliptic] [V.IsElliptic] (hj : W.j = V.j) : Nat.card W.autGroup = Nat.card V.autGroup := by
  obtain ⟨C, hC⟩ := W.exists_variableChange_of_j_eq V hj
  exact Nat.card_congr (MulAction.stabilizerEquivStabilizer hC.symm).toEquiv

variable [IsAlgClosed K] (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0)
  (W : WeierstrassCurve K) [W.IsElliptic]

include h₂ h₃ in
theorem card_autGroup_of_j_zero (h : W.j = 0) : Nat.card W.autGroup = 6 := by
  let : (shortModel (0 : K) 1).IsElliptic := shortModel_zero_one_isElliptic h₂ h₃
  have h' : (shortModel (0 : K) 1).j = 0 := (shortModel (0 : K) 1).j_eq_zero (by simp [shortModel, c₄, b₂, b₄])
  rw [card_autGroup_eq_of_j_eq (h.trans h'.symm)]
  let e := shortAutEquiv (0 : K) 1 6 (by decide) fun g ↦ by
    rw [fixes_shortModel_iff h₂ h₃]
    simp
  rw [Nat.card_congr e]
  apply card_rootsOfOne
  simpa only [Nat.cast_ofNat, show (6 : K) = 2 * 3 by ring] using mul_ne_zero h₂ h₃

include h₂ h₃ in
theorem card_autGroup_of_j_1728 (h : W.j = 1728) : Nat.card W.autGroup = 4 := by
  let : (shortModel (-1 : K) 0).IsElliptic := shortModel_negOne_zero_isElliptic h₂
  have h' : (shortModel (-1 : K) 0).j = 1728 := by
    have hc : (shortModel (-1 : K) 0).c₄ = 48 := by simp [shortModel, c₄, b₂, b₄]; ring
    have hΔ : (shortModel (-1 : K) 0).Δ = 64 := TauCeti.CurveX3SubX.Δ_curve K
    have hn : (64 : K) ≠ 0 := by
      rw [show (64 : K) = 2 ^ 6 by ring]
      exact pow_ne_zero _ h₂
    rw [j_eq, hΔ, hc]
    field_simp
    ring
  rw [card_autGroup_eq_of_j_eq (h.trans h'.symm)]
  let e := shortAutEquiv (-1 : K) 0 4 (by decide) fun g ↦ by
    rw [fixes_shortModel_iff h₂ h₃]
    simp
  rw [Nat.card_congr e]
  apply card_rootsOfOne
  simpa only [Nat.cast_ofNat, show (4 : K) = 2 * 2 by ring] using mul_ne_zero h₂ h₂

omit [IsAlgClosed K] in
theorem card_autGroup_of_j_other (h₀ : W.j ≠ 0) (h₁₇₂₈ : W.j ≠ 1728) :
    Nat.card W.autGroup = 2 := by
  rw [Nat.card_congr (W.autGroupMulEquiv h₀ h₁₇₂₈).toEquiv]
  simp

#print axioms card_autGroup_of_j_zero
#print axioms card_autGroup_of_j_1728

end

end IgusaPrincipalMass
