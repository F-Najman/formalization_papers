import DensityMordellLangPointedSelectedFactor

/-! # A selected bad chart gives a bounded actual pointed descent step -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TopologicalSpace
open MvPolynomial Finset Height

namespace GonalityDensity

universe u

variable {k σ : Type u} [Field k] [NumberField k] [Fintype σ] [Nonempty σ] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- A bad selected chart lowers the dimension of the actual polarized state
while preserving its original rational point. The next equation height
is linear in the old cut budget. -/
theorem exists_smaller_pointedProjectiveFactor_of_selected_bad
    (idx : Fin (N+1) ≃ σ) (X : Over S) (i : X.left ⟶ Proj G)
    [IsClosedImmersion i] (hi : i ≫ Proj.toSpecCoeff G = X.hom)
    (s d m D B : ℕ) (hσ : s+(d+2) = Fintype.card σ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ V : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ {x : S ⟶ X.left} (v : PointedProjectiveFactor idx X i x),
      v.codim = s → v.dim = d+1 → v.m = m → v.degreeCap ≤ D →
      ∀ (a : σ → k) (ha : a ≠ 0), polynomialProjectivePointOver (k := k) a ha = x ≫ i →
      SelectedFactorBad v.p.asHomogeneousIdeal a (∑ j, (v.equations j).logHeight) B C →
      ∃ (w : PointedProjectiveFactor idx X i x),
        w.m = v.m+1 ∧ w.dim = d ∧ w.codim = s+1 ∧ w.cap ≤ (B+1)*v.cap ∧
        w.degreeCap ≤ max D V ∧
        (∑ j, (w.equations j).logHeight) ≤ K*(1+∑ j, (v.equations j).logHeight) := by
  obtain ⟨V,K,hK,h⟩ :=
    exists_smaller_projective_descent_factor idx X i hi s d m D (B+1) hσ
  let K' := K*(1+C)+1
  refine ⟨V,K',by dsimp [K']; positivity,?_⟩
  intro x v hs hd hm hD a ha hrep hBad
  obtain ⟨Q,t,_,_,ht,htB,hQ,_,hQH,_,_,_,hn,hvan⟩ := hBad
  have hx := v.cut_mem_retained_rational_point a ha hrep hQ hvan
  obtain ⟨w,T,hwM,hwD,hwS,hwC,hwCap,hT,hwH⟩ :=
    h v hs hd hm hD Q t ht htB hQ hn hx
  refine ⟨w,hwM,hwD,hwS,?_,hwCap,?_⟩
  · rw [hwC]
    exact Nat.mul_le_mul_right _ htB
  · let hCut := ∑ j, (v.equations j).logHeight
    have hh : 1+Q.logHeight+hCut ≤ (1+C)*(1+hCut) := by linarith only [hQH]
    have hT' := hT.trans (mul_le_mul_of_nonneg_left hh hK)
    have hB := add_le_add_left hT' hCut
    rw [hwH]
    dsimp only [K']
    nlinarith only [hB]

#print axioms exists_smaller_pointedProjectiveFactor_of_selected_bad

end GonalityDensity
