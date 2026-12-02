import IgusaPrimeRatioGeneric
import IgusaRatioGoodReduction

/-! # The marked ratio has no poles above finite j -/

open TauCeti IgusaMarkedTower IgusaModularDegree IgusaTameGenus
open WeierstrassCurve
namespace IgusaPrimeRatio
noncomputable section

variable {K : Type} [Field K] {N p : ℕ} [NeZero N]
    (T : Mark K p N)

theorem ratio_regular_of_j_regular (hN : 4 ≤ N) (v : Place K T.base.functionField)
    (hj : 0 ≤ v.ord (tameJ T)) : 0 ≤ v.ord (ratio T) := by
  classical
  obtain ⟨W,hW,P,Q,hjW,hP,hQ,hNQ,hz⟩ := exists_ratio_equation T
  let : W.IsElliptic := hW
  have hnP : N • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hP])
  have hnon (m : ℕ) (hm : 0 < m) (hm' : m < N) : m • P ≠ 0 := by
    intro h
    have H := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    rw [hP] at H
    exact hm'.not_ge (Nat.le_of_dvd hm H)
  have hjv : IsLocalization.IsInteger v.integers W.j :=
    ⟨⟨W.j,v.mem_integers_iff_ord_nonneg.mpr (hjW ▸ hj)⟩,rfl⟩
  let i : K →+* v.integers := (algebraMap K T.base.functionField).codRestrict _ v.algebraMap_mem_integers
  have hn : IsUnit (N : v.integers) := by simpa using (isUnit_iff_ne_zero.mpr T.tame).map i
  obtain ⟨a,ha⟩ := isInteger_markedXRatio_of_isInteger_j W hjv hn P Q hnP hNQ hQ
    (by simpa only [two_smul] using hnon 2 (by decide) (by omega))
    (by simpa only [show (3 : ℕ) = 2+1 by rfl, succ_nsmul, two_smul] using hnon 3 (by decide) (by omega))
  apply v.mem_integers_iff_ord_nonneg.mp
  rw [hz,← ha]
  exact a.property

#print axioms ratio_regular_of_j_regular

end
end IgusaPrimeRatio
