import Remark35ComplexSharp
import TauCeti.NumberTheory.ModularForms.WithCenter

/-! The congruence subgroup of the intermediate diamond quotient in Remark 3.5. -/
open TauCeti CongruenceSubgroup Matrix Matrix.SpecialLinearGroup Theorem12
open scoped MatrixGroups Pointwise Manifold ContDiff
namespace Remark35DiamondGroup
noncomputable section

abbrev H := Gamma0 25 ⊓ Gamma1 5

/-- The diagonal change of lattice used in the paper. -/
def diagonal : GL(2,ℚ)⁺ :=
  ⟨GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 5] (by norm_num [det_fin_two_of]), by
    rw [Matrix.mem_glpos, GeneralLinearGroup.val_det_apply]
    change 0 < (!![1, 0; 0, (5 : ℚ)]).det
    norm_num [det_fin_two_of]⟩

private theorem conjugate_matrix (g : SL(2,ℤ)) (b : ℤ) (hb : g 0 1 = (5 : ℕ) * b) :
    diagonal.val * mapGL ℚ g * diagonal.val⁻¹ = mapGL ℚ (conjInvScale 5 g b hb) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Units.ext
  change !![1, 0; 0, (5:ℚ)] * g.val.map (Int.castRingHom ℚ) =
    (conjInvScale 5 g b hb).val.map (Int.castRingHom ℚ) * !![1, 0; 0, 5]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb, mul_comm]

/-- Conjugation by diag(1,5) takes Γ(5) onto Γ₀(25) ∩ Γ₁(5) over ℚ. -/
theorem conjugacy : ConjAct.toConjAct diagonal.val • (Gamma 5).map (mapGL ℚ) = H.map (mapGL ℚ) := by
  ext u
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    obtain ⟨ha,hb,hc,hd⟩ := Gamma_mem.mp hg
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hb
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc
    refine ⟨conjInvScale 5 g b hb, ⟨?_, ?_⟩, (conjugate_matrix g b hb).symm⟩
    · apply mem_Gamma0_iff_dvd.mpr
      refine ⟨c, ?_⟩
      simp [hc]; ring
    · apply (Gamma1_mem 5 _).mpr
      simp [ha, hd, show (5 : ZMod 5) = 0 by decide]
  · rintro ⟨g, ⟨h0,h1⟩,rfl⟩
    obtain ⟨c,hc⟩ := mem_Gamma0_iff_dvd.mp h0
    have hc' : g 1 0 = (5:ℕ) * (5*c) := by rw [hc]; push_cast; ring
    let s := conjScale 5 g (5*c) hc'
    have hb : s 0 1 = (5:ℕ) * g 0 1 := by simp [s]
    have hs : s ∈ Gamma 5 := by
      obtain ⟨ha,hd,_⟩ := (Gamma1_mem 5 g).mp h1
      simp [s, ha, hd, show (5 : ZMod 5) = 0 by decide]
    have hback : conjInvScale 5 s (g 0 1) hb = g := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [s, hc']
    refine ⟨_, ⟨s,hs,rfl⟩, ?_⟩
    rw [ConjAct.toConjAct_smul, conjugate_matrix s (g 0 1) hb, hback]

theorem index_and_sphere : modularIndex H = 60 ∧
    Nonempty (analyticCurve H ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :=
  Remark35Complex.index_and_sphere_of_ratConj_gammaFive diagonal conjugacy

/-- The principal sign representatives give the intermediate group at every multiple of 25. -/
theorem level_le (n : ℕ) : Gamma1 (25*n) ≤ H := by
  exact le_inf ((Gamma1_le_Gamma1_of_dvd (dvd_mul_right 25 n)).trans (Gamma1_le_Gamma0 25))
    (Gamma1_le_Gamma1_of_dvd (dvd_trans (by decide : 5 ∣ 25) (dvd_mul_right 25 n)))

/-- In the projective action the allowed diamond labels are precisely ±1 modulo 5. -/
theorem mem_withCenter_iff (g : SL(2,ℤ)) : g ∈ H.withCenter ↔
    g ∈ Gamma0 25 ∧ ((g 1 1 : ZMod 5) = 1 ∨ (g 1 1 : ZMod 5) = -1) := by
  rw [Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg]
  constructor
  · rintro ⟨y, ⟨h0,h1⟩, rfl | rfl⟩
    · exact ⟨h0, Or.inl (mem_Gamma1_iff.mp h1).2⟩
    · have h0' := Gamma0_mem.mp h0
      have h1' := (mem_Gamma1_iff.mp h1).2
      exact ⟨Gamma0_mem.mpr (by simpa using h0'), Or.inr (by simpa using h1')⟩
  · rintro ⟨h0, h | h⟩
    · exact ⟨g, ⟨h0, mem_Gamma1_iff.mpr ⟨Gamma0_le_Gamma0_of_dvd (by decide : 5 ∣ 25) h0,h⟩⟩,
        Or.inl rfl⟩
    · have hneg : -g ∈ Gamma0 25 := Gamma0_mem.mpr (by simpa using Gamma0_mem.mp h0)
      exact ⟨-g, ⟨hneg, mem_Gamma1_iff.mpr
        ⟨Gamma0_le_Gamma0_of_dvd (by decide : 5 ∣ 25) hneg, by simp [h]⟩⟩, Or.inr (neg_neg g).symm⟩

#print axioms mem_withCenter_iff

#print axioms conjugacy
#print axioms index_and_sphere
#print axioms level_le
end
end Remark35DiamondGroup
