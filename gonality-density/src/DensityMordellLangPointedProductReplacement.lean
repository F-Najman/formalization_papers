import DensityMordellLangPointedDescentFactor
import DensityMordellLangUniformDimensionDescent

/-! # Replacing one pointed factor in a bounded projective product -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MvPolynomial Finset

namespace GonalityDensity
universe u

variable {k σ : Type u} [Field k] [NumberField k] [Fintype σ] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => MvPolynomial.homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- Uniform replacement constants, taking the finite maximum over all
admissible equation counts and codimensions. The selected equation's
weighted height is charged only to the factor that is cut. -/
theorem exists_uniform_pointed_product_replacement
    [Nonempty σ] (idx : Fin (N+1) ≃ σ) (X : Over S) (i : X.left ⟶ Proj G)
    [IsClosedImmersion i] (hi : i ≫ Proj.toSpecCoeff G = X.hom) (U L : ℕ) (B : ℝ)
    (hB : 0 ≤ B) :
    ∃ V : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ {I : Type*} [Fintype I] (x : I → (S ⟶ X.left)) (v : ∀ j, PointedProjectiveFactor idx X i (x j))
      (a : I → ℕ),
      (∀ j, (v j).m ≤ U ∧ (v j).degreeCap ≤ U ∧ (v j).cap ≤ U) →
      let h (j : I) := ∑ b, ((v j).equations b).logHeight
      let H := ∑ j, (a j : ℝ)^2*(1+h j)
      ∀ j : I, 0 < (v j).dim → ∀ (t : ℕ) (Q : MvPolynomial σ k),
        0 < t → t ≤ L → Q.IsHomogeneous t → Q ∉ (v j).p.asHomogeneousIdeal →
        Q ∈ (i (x j (IsLocalRing.closedPoint k))).asHomogeneousIdeal →
        (a j : ℝ)^2*Q.logHeight ≤ B*H →
        ∃ w : ∀ j, PointedProjectiveFactor idx X i (x j),
          (∑ j,(w j).dim) < ∑ j,(v j).dim ∧
          (∀ j, (w j).m ≤ V ∧ (w j).degreeCap ≤ V ∧ (w j).cap ≤ V) ∧
          (∑ j, (a j : ℝ)^2*(1+∑ b,((w j).equations b).logHeight)) ≤ K*H := by
  classical
  let c := Fintype.card σ
  let T := {t : Fin (c+1) × Fin (c+1) × Fin (U+1) // t.1.val+(t.2.1.val+2) = c}
  have localStep (t : T) := exists_smaller_projective_descent_factor idx X i hi
    t.val.1.val t.val.2.1.val t.val.2.2.val U L t.property
  choose v₀ k₀ hk₀ step using localStep
  obtain ⟨vMax,hvMax⟩ := Finite.bddAbove_range v₀
  obtain ⟨kMax,hkMax⟩ := Finite.bddAbove_range k₀
  let V := max (max (U+1) (L*U)) vMax
  let K := 1+(max 0 kMax)*(1+B)
  refine ⟨V,K,by dsimp [K]; positivity,?_⟩
  intro I _ x v a hu h H j hd t Q ht htL hQ hp hx hQH
  let d := (v j).dim-1
  have hd' : (v j).dim = d+1 := by dsimp [d]; omega
  have hs := (v j).codimension
  change (v j).codim+((v j).dim+1) = c at hs
  let z : T := ⟨(⟨(v j).codim,by omega⟩,⟨d,by omega⟩,⟨(v j).m,by have := (hu j).1; omega⟩),by dsimp; omega⟩
  obtain ⟨w,T',hwm,hwd,_,hwc,hwD,hTH,hwH⟩ :=
    step z (v j) rfl hd' rfl (hu j).2.1 Q t ht htL hQ hp hx
  change w.dim = d at hwd
  let w' := Function.update v j w
  refine ⟨w',?_,?_,?_⟩
  · apply Finset.sum_lt_sum
    · intro l _
      by_cases hl : l=j
      · subst l; simp only [w',Function.update_self,hwd]; omega
      · simp only [w',Function.update_of_ne hl,le_refl]
    · refine ⟨j,mem_univ _,?_⟩
      simp only [w',Function.update_self,hwd]
      omega
  · have hUV : U ≤ V := (Nat.le_succ U).trans ((le_max_left ..).trans (le_max_left ..))
    intro l
    by_cases hl : l=j
    · subst l
      simp only [w',Function.update_self]
      refine ⟨hwm ▸ (Nat.succ_le_succ (hu j).1).trans ((le_max_left ..).trans (le_max_left ..)),?_,?_⟩
      · exact hwD.trans (max_le hUV ((hvMax (Set.mem_range_self z)).trans (le_max_right ..)))
      · rw [hwc]
        exact (Nat.mul_le_mul htL (hu j).2.2).trans ((le_max_right ..).trans (le_max_left ..))
    · simp only [w',Function.update_of_ne hl]
      exact ⟨(hu l).1.trans hUV,(hu l).2.1.trans hUV,(hu l).2.2.trans hUV⟩
  · have hh (l : I) : 0 ≤ h l := Finset.sum_nonneg fun _ _ ↦ MvPolynomial.logHeight_nonneg _
    have hsingle : (a j : ℝ)^2*(1+h j) ≤ H := Finset.single_le_sum
      (f:=fun l ↦ (a l : ℝ)^2*(1+h l)) (fun l _ ↦ mul_nonneg (sq_nonneg _) (by linarith [hh l])) (mem_univ j)
    have hnew : (a j : ℝ)^2*T'.logHeight ≤ max 0 kMax*((1+B)*H) := by
      calc
        _ ≤ (a j : ℝ)^2*(k₀ z*(1+Q.logHeight+h j)) := mul_le_mul_of_nonneg_left hTH (sq_nonneg _)
        _ = k₀ z * ((a j : ℝ)^2*(1+h j) + (a j : ℝ)^2*Q.logHeight) := by ring
        _ ≤ max 0 kMax * ((1+B)*H) := by
          apply mul_le_mul ((hkMax (Set.mem_range_self z)).trans (le_max_right ..)) _ _ (le_max_left ..)
          · linarith only [hsingle,hQH]
          · exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hh j]))
              (mul_nonneg (sq_nonneg _) (MvPolynomial.logHeight_nonneg _))
    have he (l : I) : (a l : ℝ)^2*(1+∑ b,((w' l).equations b).logHeight) =
        (a l : ℝ)^2*(1+h l)+(if l=j then (a j : ℝ)^2*T'.logHeight else 0) := by
      by_cases hl : l=j
      · subst l
        have hs : (∑ b,((w' j).equations b).logHeight) = T'.logHeight + h j :=
          (congrArg (fun q : PointedProjectiveFactor idx X i (x j) ↦ ∑ b,(q.equations b).logHeight)
            (Function.update_self j w v)).trans hwH
        rw [hs,if_pos rfl]
        ring
      · have hs : (∑ b,((w' l).equations b).logHeight) = h l :=
          congrArg (fun q : PointedProjectiveFactor idx X i (x l) ↦ ∑ b,(q.equations b).logHeight)
            (Function.update_of_ne hl w v)
        rw [hs,if_neg hl,add_zero]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change H + (a j : ℝ)^2*T'.logHeight ≤ K*H
    dsimp only [K]
    linarith only [hnew]

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_pointed_product_replacement
