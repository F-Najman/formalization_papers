import Theorem12SquareLevel
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Conj

open TauCeti CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise Manifold
namespace Theorem12
noncomputable section

variable {M : ℕ} [NeZero M]

/-- Conjugating Γ₁(M²) by diag(M,1) lands in Γ(M). -/
theorem squareConjugate_le_principal : gamma1Conj M (M^2) ≤ Gamma M := by
  intro g hg
  have ht := gamma1Conj_le_Gamma1 (q := M) (M := M) (by simp [pow_two]) hg
  obtain ⟨a, d, c⟩ := (Gamma1_mem M g).mp ht
  refine Gamma_mem.mpr ⟨a, ?_, c, d⟩
  obtain ⟨δ, hδ, t, h, rfl⟩ := mem_gamma1Conj_iff.mp hg
  simp [conjScale]

omit [NeZero M] in
private lemma offdiag_dvd (g : Gamma M) :
    (M : ℤ) ∣ g.val 0 1 ∧ (M : ℤ) ∣ g.val 1 0 :=
  ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma_mem.mp g.property).2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma_mem.mp g.property).2.2.1⟩

omit [NeZero M] in
private lemma diag_dvd (g : Gamma M) : (M : ℤ) ∣ g.val 1 1 - 1 :=
  (mem_Gamma1_iff_dvd_lowerRow.mp (Gamma_le_Gamma1 _ g.property)).2

private theorem mem_squareConjugate_iff (g : Gamma M) :
    g.val ∈ gamma1Conj M (M^2) ↔ (M:ℤ)^2 ∣ g.val 1 1 - 1 := by
  constructor
  · intro hg
    obtain ⟨δ,hδ,c,hc,he⟩ := mem_gamma1Conj_iff.mp hg
    have := (mem_Gamma1_iff_dvd_lowerRow.mp hδ).2
    simpa [← he] using this
  · intro h
    obtain ⟨b,hb⟩ := (offdiag_dvd g).1
    let δ := conjInvScale M g.val b hb
    have hc : δ 1 0 = M * g.val 1 0 := conjInvScale_apply_one_zero .. 
    have hδ : δ ∈ Gamma1 (M^2) := mem_Gamma1_of_dvd_lowerRow (by
      obtain ⟨v,hv⟩ := (offdiag_dvd g).2
      refine ⟨v, ?_⟩
      rw [hc, hv, Nat.cast_pow]
      ring) (by simpa [δ,conjInvScale] using h)
    exact mem_gamma1Conj_iff.mpr ⟨δ,hδ,g.val 1 0,hc,conjScale_conjInvScale ..⟩

/-- On Γ(M) the bottom-right entry is 1+Mt. Its linear coefficient mod M
is a character whose kernel is the square-level conjugate. -/
private def squareCharacter (M : ℕ) [NeZero M] : Gamma M →* Multiplicative (ZMod M) where
  toFun g := Multiplicative.ofAdd (((g.val 1 1 - 1) / M : ℤ) : ZMod M)
  map_one' := by simp
  map_mul' g h := by
    obtain ⟨a,ha⟩ := diag_dvd g
    obtain ⟨b,hb⟩ := diag_dvd h
    obtain ⟨c,hc⟩ := (offdiag_dvd g).2
    obtain ⟨d,hd⟩ := (offdiag_dvd h).1
    have hM : (M:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
    have H : ((g*h).val 1 1 - 1) = M*(a+b+M*(a*b+c*d)) := by
      change ((g.val.val * h.val.val) 1 1 - 1) = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, hc, hd,
        show g.val 1 1 = 1+M*a by linarith, show h.val 1 1 = 1+M*b by linarith]
      ring
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_+_)
    congr 1
    rw [H,ha,hb,Int.mul_ediv_cancel_left _ hM,Int.mul_ediv_cancel_left _ hM,Int.mul_ediv_cancel_left _ hM]
    simp

private theorem squareCharacter_surjective (M : ℕ) [NeZero M] :
    Function.Surjective (squareCharacter M) := by
  intro u
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective u.toAdd
  let t := (M:ℤ)*a
  let g : SL(2,ℤ) := ⟨!![1-t,-t;t,1+t], by simp [Matrix.det_fin_two_of]; ring⟩
  have hg : g ∈ Gamma M := by rw [Gamma_mem]; simp [g,t]
  refine ⟨⟨g,hg⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  change (((g 1 1 - 1) / M : ℤ) : ZMod M) = u.toAdd
  simpa [g,t,NeZero.ne M] using ha

theorem squareConjugate_relIndex (M : ℕ) [NeZero M] :
    (gamma1Conj M (M^2)).relIndex (Gamma M) = M := by
  have hk : (gamma1Conj M (M^2)).subgroupOf (Gamma M) = (squareCharacter M).ker := by
    ext g
    change g.val ∈ gamma1Conj M (M^2) ↔ (((g.val 1 1 - 1) / M : ℤ) : ZMod M) = 0
    rw [mem_squareConjugate_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨a,ha⟩ := diag_dvd g
    have hm : (M:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
    simp [ha, pow_two]
  rw [Subgroup.relIndex, hk, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (squareCharacter_surjective M),
    Nat.card_congr Subgroup.topEquiv.toEquiv]
  change Nat.card (ZMod M) = _
  exact Nat.card_zmod M

#print axioms squareConjugate_relIndex
end
end Theorem12
