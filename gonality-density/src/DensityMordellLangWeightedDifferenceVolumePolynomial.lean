import DensityMordellLangGeometricWeightPolynomial
import DensityMordellLangDifferenceQuadraticClass
import DensityMordellLangWeightGrid

/-!
# The homogeneous leading Euler coefficient of the weighted difference

The cubical formula gives the fixed line classes and the quadratic
integer exponents. Their top Euler coefficient is a homogeneous
polynomial in the weights. The separate degree bound in each weight
can then be used to give the homogeneity comparison.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [Infinite k] {J : AbelianVariety k} {n N : ℕ}

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "P" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k))

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual weighted difference line has a homogeneous top Euler
coefficient of total weight degree twice the ambient dimension bound. -/
theorem exists_weightedDifference_leadingWeightPolynomial
    {X : Fin (n + 1) → Over B} [((∏ᶜ X).left).Over B]
    (E : (∏ᶜ X).left ⟶ P) [IsClosedImmersion E] [E.IsOver B]
    (d : ℕ) (hd : topologicalKrullDim (∏ᶜ X).left ≤ (d : WithBot ℕ∞))
    (A : InvertibleSheaf (∏ᶜ X).left) (hA : (LineBundleClass.mk A).IsAmple)
    (hAG : A.IsGloballyGenerated) (e : ∀ i, X i ⟶ G) (L : LineBundleClass J.toScheme)
    (hSym : LineBundleClass.pullback (ι[G]).left L = L) (hCube : CubicalLineBundleClass J L) :
    ∃ W : MvPolynomial (Fin (n + 1)) ℚ, W.IsHomogeneous (2 * d) ∧
      ∀ w : Fin (n + 1) → ℕ, ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧
        Q.coeff d = MvPolynomial.eval (fun i => (w i : ℚ)) W ∧
        ∀ m : ℤ, Q.eval (m : ℚ) = (LineBundleClass.eulerCharBelow k
          ((LineBundleClass.pullback (weightedAbelianDifference e w).left
            (differenceTargetClass (n := n) L)) ^ m) (N + 1) : ℚ) := by
  classical
  let f (i : Fin (n + 1)) := Pi.π X i ≫ e i
  let c := abelianPullbackClass J L (∏ᶜ X)
  let cl (i : Fin n) : Fin 3 → LineBundleClass (∏ᶜ X).left :=
    ![LineBundleClass.pullback (f i.succ).left L, LineBundleClass.pullback (f i.castSucc).left L,
      (cubicalCross c (Additive.ofMul (f i.succ)) (Additive.ofMul (f i.castSucc))).toMul⁻¹]
  let p (i : Fin n) : Fin 3 → MvPolynomial (Fin (n + 1)) ℤ :=
    ![MvPolynomial.X i.succ ^ 2, MvPolynomial.X i.castSucc ^ 2,
      MvPolynomial.X i.succ * MvPolynomial.X i.castSucc]
  let π := Fintype.equivFin (Fin n × Fin 3)
  have hL (i : Fin (Fintype.card (Fin n × Fin 3))) :
      ∃ M : InvertibleSheaf (∏ᶜ X).left, LineBundleClass.mk M = cl (π.symm i).1 (π.symm i).2 :=
    LineBundleClass.mk_surjective _
  choose F hF using hL
  have hP (i : Fin n) (j : Fin 3) : (p i j).IsHomogeneous 2 := by
    fin_cases j
    · exact (MvPolynomial.isHomogeneous_X ℤ i.succ).pow 2
    · exact (MvPolynomial.isHomogeneous_X ℤ i.castSucc).pow 2
    · exact (MvPolynomial.isHomogeneous_X ℤ i.succ).mul (MvPolynomial.isHomogeneous_X ℤ i.castSucc)
  obtain ⟨W, hW, hWeight⟩ := exists_geometric_leadingWeightPolynomial E d hd A hA hAG F
    (fun i => p (π.symm i).1 (π.symm i).2) 2 (fun i => hP _ _)
  refine ⟨W, hW, fun w => ?_⟩
  let w' (i : Fin (n + 1)) := (w i : ℤ)
  obtain ⟨Q, hQ, hCoeff, hEval⟩ := hWeight w'
  have hLine : (∏ j, LineBundleClass.mk (F j) ^
      MvPolynomial.eval w' (p (π.symm j).1 (π.symm j).2)) =
      LineBundleClass.pullback (weightedAbelianDifference e w).left (differenceTargetClass (n := n) L) := by
    simp_rw [hF]
    rw [← Equiv.prod_comp π (fun j => cl (π.symm j).1 (π.symm j).2 ^
      MvPolynomial.eval w' (p (π.symm j).1 (π.symm j).2))]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.prod_prod_type, weightedDifference_pullback_eq_quadratic_product e w L hSym hCube]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fin.prod_univ_succ, Fin.prod_univ_two]
    change (LineBundleClass.pullback (f i.succ).left L ^
        MvPolynomial.eval w' (MvPolynomial.X i.succ ^ 2)) *
        ((LineBundleClass.pullback (f i.castSucc).left L ^
          MvPolynomial.eval w' (MvPolynomial.X i.castSucc ^ 2)) *
        ((cubicalCross c (Additive.ofMul (f i.succ)) (Additive.ofMul (f i.castSucc))).toMul⁻¹ ^
          MvPolynomial.eval w' (MvPolynomial.X i.succ * MvPolynomial.X i.castSucc))) = _
    simp only [map_pow, map_mul, MvPolynomial.eval_X, w', ← Int.natCast_pow, ← Int.natCast_mul,
      zpow_natCast, inv_pow, div_eq_mul_inv, mul_assoc]
    rfl
  refine ⟨Q, hQ, by simpa only [w', Int.cast_natCast] using hCoeff, fun m => ?_⟩
  rw [hEval m, hLine]

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A single uniform upper bound at positive integer weights gives the
exact scaling identity in the Euler ray of the actual weighted difference. -/
theorem exists_weightedDifference_euler_ray_scaling
    {X : Fin (n + 1) → Over B} [((∏ᶜ X).left).Over B]
    (E : (∏ᶜ X).left ⟶ P) [IsClosedImmersion E] [E.IsOver B]
    (d : ℕ) (hd : topologicalKrullDim (∏ᶜ X).left ≤ (d : WithBot ℕ∞))
    (A : InvertibleSheaf (∏ᶜ X).left) (hA : (LineBundleClass.mk A).IsAmple)
    (hAG : A.IsGloballyGenerated) (e : ∀ i, X i ⟶ G) (L : LineBundleClass J.toScheme)
    (hSym : LineBundleClass.pullback (ι[G]).left L = L) (hCube : CubicalLineBundleClass J L)
    (r : Fin (n + 1) → ℕ) (hr : ∑ i, r i = 2 * d) (C : ℝ)
    (hBound : ∀ w : Fin (n + 1) → ℕ, (∀ i, 0 < w i) → ∀ Q : Polynomial ℚ,
      Q.natDegree ≤ d → (∀ m : ℤ, Q.eval (m : ℚ) = (LineBundleClass.eulerCharBelow k
        ((LineBundleClass.pullback (weightedAbelianDifference e w).left
          (differenceTargetClass (n := n) L)) ^ m) (N + 1) : ℚ)) →
      |(Q.coeff d : ℝ)| ≤ C * ∏ i, (w i : ℝ) ^ r i) :
    ∃ c : ℚ, ∀ w : Fin (n + 1) → ℕ, ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧
      Q.coeff d = c * ∏ i, (w i : ℚ) ^ r i ∧
      ∀ m : ℤ, Q.eval (m : ℚ) = (LineBundleClass.eulerCharBelow k
        ((LineBundleClass.pullback (weightedAbelianDifference e w).left
          (differenceTargetClass (n := n) L)) ^ m) (N + 1) : ℚ) := by
  obtain ⟨W, hW, hRays⟩ := exists_weightedDifference_leadingWeightPolynomial E d hd A hA hAG e L hSym hCube
  have hGrid (w : Fin (n + 1) → ℕ) (hw : ∀ i, 0 < w i) :
      |(MvPolynomial.eval (fun i => (w i : ℚ)) W : ℝ)| ≤ C * ∏ i, (w i : ℝ) ^ r i := by
    obtain ⟨Q, hQ, hLeading, hEval⟩ := hRays w
    rw [← hLeading]
    exact hBound w hw Q hQ hEval
  refine ⟨MvPolynomial.eval (fun _ => 1) W, fun w => ?_⟩
  obtain ⟨Q, hQ, hLeading, hEval⟩ := hRays w
  refine ⟨Q, hQ, hLeading.trans ?_, hEval⟩
  exact rat_eval_eq_eval_one_mul_prod_of_abs_eval_nat_le W r C (hr.symm ▸ hW) hGrid _

end
end GonalityDensity

#print axioms GonalityDensity.exists_weightedDifference_leadingWeightPolynomial

#print axioms GonalityDensity.exists_weightedDifference_euler_ray_scaling
