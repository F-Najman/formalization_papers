import IgusaAuxiliaryCommonComponent
import IgusaAuxiliaryTameDescent
import IgusaAuxiliaryOrdinaryDescent

/-! Independence of the chosen fine auxiliary marking at tame levels one and two. -/

open AlgebraicGeometry TauCeti
open IgusaGonality IgusaMarkedTower IgusaTameAction IgusaTameComponents IgusaAuxiliaryModuli
open scoped MatrixGroups IntermediateField

namespace IgusaAuxiliaryCommon

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [IsAlgClosed K] {p A B N : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero A] [NeZero B] (T : Mark K p A) (U : Mark K p B)

private theorem exists_common_marks :
    ∃ (S V : Mark K p (A * B)) (d : (ZMod (A * B))ˣ),
      reduceMark S (dvd_mul_right A B) T.tame T.fine = T ∧
      reduceMark V (dvd_mul_left B A) U.tame U.fine = U ∧
      (diagIso S.tame S.fine d).hom S.point ∈ connectedComponent V.point := by
  classical
  have htame : ((A * B : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero T.tame U.tame
  have h4 : 4 ≤ A * B := (show 4 ≤ 3 * 3 by decide).trans (Nat.mul_le_mul T.fine U.fine)
  have h3 : 3 ≤ A * B := by omega
  obtain ⟨S, hS⟩ := exists_reduceMark_eq T (dvd_mul_right A B) htame h3
  obtain ⟨V, hV⟩ := exists_reduceMark_eq U (dvd_mul_left B A) htame h3
  obtain ⟨c, hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) htame h4
  obtain ⟨d, hd⟩ := diagonal_moves_into htame h3 hc S.point V.point
  exact ⟨S, V, d, hS, hV, hd⟩

private abbrev pullTame {M : ℕ} [NeZero M] (V : Mark K p M) (hNM : N ∣ M)
    (H : Subgroup (LevelGroup p 0 N)) :=
  V.tameFixed (Theorem12.tameComponent_stable V) (H.comap (tameReduction p 0 hNM))

private abbrev pullPositive {M : ℕ} [NeZero M] (V : Mark K p M) (hNM : N ∣ M) (n : ℕ)
    (H : Subgroup (LevelGroup p (n+1) N)) :=
  V.jointFixed (Theorem12.tameComponent_stable V) n (H.comap (tameReduction p (n+1) hNM))

private def tameRefinementOfEq {M D : ℕ} [NeZero M] [NeZero D]
    (S : Mark K p M) (hDM : D ∣ M) (hD : (D : K) ≠ 0) (h3D : 3 ≤ D)
    (V : Mark K p D) (hV : reduceMark S hDM hD h3D = V)
    (H : Subgroup (LevelGroup p 0 D)) :
    V.tameFixed (Theorem12.tameComponent_stable V) H ≃ₐ[K] pullTame S hDM H := by
  cases hV
  exact IgusaAuxiliaryDescent.tame_refinement S hDM hD h3D H

private def positiveRefinementOfEq {M D : ℕ} [NeZero M] [NeZero D]
    (S : Mark K p M) (hDM : D ∣ M) (hD : (D : K) ≠ 0) (h3D : 3 ≤ D)
    (V : Mark K p D) (hV : reduceMark S hDM hD h3D = V)
    (n : ℕ) (H : Subgroup (LevelGroup p (n+1) D)) :
    V.jointFixed (Theorem12.tameComponent_stable V) n H ≃ₐ[K] pullPositive S hDM n H := by
  cases hV
  exact IgusaAuxiliaryOrdinary.positive_refinement S hDM hD h3D n H

variable (hNA : N ∣ A) (hNB : N ∣ B) (hN₀ : 0 < N) (hN₂ : N ≤ 2)

include hN₀ hN₂

/-- Any two chosen fine marked presentations at retained level one or two give
isomorphic tame quotient fields. -/
theorem tame_pulledBack_comparison (H : Subgroup (LevelGroup p 0 N)) :
    Nonempty (pullTame T hNA H ≃ₐ[K] pullTame U hNB H) := by
  obtain ⟨S, V, d, hS, hV, hd⟩ := exists_common_marks T U
  let hA := dvd_mul_right A B
  let hB := dvd_mul_left B A
  let hP := hNA.trans hA
  have eT : pullTame T hNA H ≃ₐ[K] pullTame S hP H := by
    refine (tameRefinementOfEq S hA T.tame T.fine T hS
      (H.comap (tameReduction p 0 hNA))).trans (IntermediateField.equivOfEq ?_)
    unfold pullTame
    rw [comap_tameReduction_comp hNA hA]
  have eU : pullTame U hNB H ≃ₐ[K] pullTame V hP H := by
    refine (tameRefinementOfEq V hB U.tame U.fine U hV
      (H.comap (tameReduction p 0 hNB))).trans (IntermediateField.equivOfEq ?_)
    unfold pullTame
    rw [comap_tameReduction_comp hNB hB]
  let e := tameFixed_changeComponent S V (secondDiagonal (A * B) d) hd hP
    (reduceGL_secondDiagonal_eq_one hP hN₀ hN₂ d)
    (Theorem12.tameComponent_stable S) (Theorem12.tameComponent_stable V) H
  exact ⟨eT.trans (e.symm.trans eU.symm)⟩

/-- At every positive Igusa exponent the common refinement gives the same
low-level quotient field for any two fine marked presentations. -/
theorem positive_pulledBack_comparison (n : ℕ) (H : Subgroup (LevelGroup p (n+1) N)) :
    Nonempty (pullPositive T hNA n H ≃ₐ[K] pullPositive U hNB n H) := by
  obtain ⟨S, V, d, hS, hV, hd⟩ := exists_common_marks T U
  let hA := dvd_mul_right A B
  let hB := dvd_mul_left B A
  let hP := hNA.trans hA
  have eT : pullPositive T hNA n H ≃ₐ[K] pullPositive S hP n H := by
    refine (positiveRefinementOfEq S hA T.tame T.fine T hS n
      (H.comap (tameReduction p (n+1) hNA))).trans (IntermediateField.equivOfEq ?_)
    unfold pullPositive
    rw [comap_tameReduction_comp hNA hA]
  have eU : pullPositive U hNB n H ≃ₐ[K] pullPositive V hP n H := by
    refine (positiveRefinementOfEq V hB U.tame U.fine U hV n
      (H.comap (tameReduction p (n+1) hNB))).trans (IntermediateField.equivOfEq ?_)
    unfold pullPositive
    rw [comap_tameReduction_comp hNB hB]
  let e := positiveFixed_changeComponent S V (secondDiagonal (A * B) d) hd hP
    (reduceGL_secondDiagonal_eq_one hP hN₀ hN₂ d)
    (Theorem12.tameComponent_stable S) (Theorem12.tameComponent_stable V) n H
  exact ⟨eT.trans (e.symm.trans eU.symm)⟩

/-- The actual iterated tame invariant fields at retained level one or two are
independent up to ground-field isomorphism of the auxiliary level and mark. -/
theorem tame_auxiliary_comparison (H : Subgroup (LevelGroup p 0 N)) :
    Nonempty (IntermediateField.fixedField (H.map (T.auxiliaryTameAction hNA)) ≃ₐ[K]
      IntermediateField.fixedField (H.map (U.auxiliaryTameAction hNB))) := by
  obtain ⟨f⟩ := tame_pulledBack_comparison T U hNA hNB hN₀ hN₂ H
  exact ⟨(T.auxiliaryTameFixedEquiv hNA H).trans (f.trans (U.auxiliaryTameFixedEquiv hNB H).symm)⟩

/-- The actual iterated positive invariant fields at retained level one or two are
independent up to ground-field isomorphism of the auxiliary level and mark. -/
theorem positive_auxiliary_comparison (n : ℕ) (H : Subgroup (LevelGroup p (n+1) N)) :
    Nonempty (IntermediateField.fixedField (H.map (T.auxiliaryPositiveAction hNA n)) ≃ₐ[K]
      IntermediateField.fixedField (H.map (U.auxiliaryPositiveAction hNB n))) := by
  obtain ⟨f⟩ := positive_pulledBack_comparison T U hNA hNB hN₀ hN₂ n H
  exact ⟨(T.auxiliaryPositiveFixedEquiv hNA n H).trans
    (f.trans (U.auxiliaryPositiveFixedEquiv hNB n H).symm)⟩

#print axioms tame_pulledBack_comparison
#print axioms positive_pulledBack_comparison
#print axioms tame_auxiliary_comparison
#print axioms positive_auxiliary_comparison

end

end IgusaAuxiliaryCommon
