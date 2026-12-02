import DensityMordellLangPointedProductReplacement

/-! # Uniformizing the positive-dimensional pointed cut over all bounded profiles -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Finset
namespace GonalityDensity

universe u

variable {k σ : Type u} [Field k] [NumberField k] [Fintype σ] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => MvPolynomial.homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)

noncomputable def pointedProductBudget {idx : Fin (N+1) ≃ σ} {X : Over S} {i : X.left ⟶ Proj G}
    {I : Type*} [Fintype I] {x : I → (S ⟶ X.left)}
    (v : ∀ j, PointedProjectiveFactor idx X i (x j)) (a : I → ℕ) : ℝ :=
  ∑ j, (a j : ℝ)^2*(1+∑ b,((v j).equations b).logHeight)

def pointedProductSize {idx : Fin (N+1) ≃ σ} {X : Over S} {i : X.left ⟶ Proj G}
    {I : Type*} [Fintype I] {x : I → (S ⟶ X.left)}
    (v : ∀ j, PointedProjectiveFactor idx X i (x j)) : ℕ :=
  Finset.univ.sup fun j ↦ max (v j).m (max (v j).degreeCap (v j).cap)

theorem pointedProductSize_le_iff {idx : Fin (N+1) ≃ σ} {X : Over S} {i : X.left ⟶ Proj G}
    {I : Type*} [Fintype I] {x : I → (S ⟶ X.left)}
    (v : ∀ j, PointedProjectiveFactor idx X i (x j)) (U : ℕ) :
    pointedProductSize v ≤ U ↔ ∀ j, (v j).m ≤ U ∧ (v j).degreeCap ≤ U ∧ (v j).cap ≤ U := by
  simp [pointedProductSize,Finset.sup_le_iff,max_le_iff]

/-- Passing from constants for one fixed positive-dimensional profile to a
uniform bound for every product of pointed factors of bounded complexity.
A single terminal factor ends the descent. Otherwise a proper equation
replaces a factor, and its weight multiplies the cost of that equation. -/
theorem one_coordinate_of_pointed_projective_cut_alternative
    [Nonempty σ] (idx : Fin (N+1) ≃ σ) (X : Over S) (i : X.left ⟶ Proj G)
    [IsClosedImmersion i] (hi : i ≫ Proj.toSpecCoeff G = X.hom)
    {I P W : Type*} [Fintype I] (x : P → I → (S ⟶ X.left))
    (a : W → I → ℕ) (h : P → I → ℝ) (Δ : P → W → ℝ) (hΔ : ∀ p w, 0 ≤ Δ p w)
    (sep : ℕ → W → Prop) (hsep : ∀ {g g' w}, g ≤ g' → sep g' w → sep g w)
    (terminal : ∀ U : ℕ, ∃ E : ℝ, 0 ≤ E ∧
      ∀ p j (v : PointedProjectiveFactor idx X i (x p j)), v.dim = 0 →
      v.m ≤ U → v.degreeCap ≤ U → h p j ≤ E*(1+∑ b,(v.equations b).logHeight))
    (positive : ∀ (dim codim m : I → ℕ) (U : ℕ),
      (∀ j, 0 < dim j) → (∀ j, codim j+(dim j+1) = Fintype.card σ) →
      ∃ (g L : ℕ) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
      ∀ p (v : ∀ j, PointedProjectiveFactor idx X i (x p j))
        (w : W), (∀ j, (v j).dim = dim j ∧ (v j).codim = codim j ∧ (v j).m = m j) →
        pointedProductSize v ≤ U → sep g w →
        (∃ j, (a w j : ℝ)^2*h p j ≤ A*Δ p w + B*pointedProductBudget v (a w)) ∨
          ∃ (j : I) (t : ℕ) (Q : MvPolynomial σ k), 0 < t ∧ t ≤ L ∧ Q.IsHomogeneous t ∧
            Q ∉ (v j).p.asHomogeneousIdeal ∧ Q ∈ (i (x p j (IsLocalRing.closedPoint k))).asHomogeneousIdeal ∧
            (a w j : ℝ)^2*Q.logHeight ≤ B*pointedProductBudget v (a w)) :
    ∀ D U : ℕ, ∃ (g : ℕ) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
      ∀ p (v : ∀ j, PointedProjectiveFactor idx X i (x p j)) w,
        (∑ j,(v j).dim) ≤ D → pointedProductSize v ≤ U → sep g w →
        ∃ j, (a w j : ℝ)^2*h p j ≤ A*Δ p w + B*pointedProductBudget v (a w) := by
  classical
  let State (p : P) := ∀ j, PointedProjectiveFactor idx X i (x p j)
  let H (p : P) (v : State p) (w : W) := pointedProductBudget v (a w)
  have hn (p : P) (v : State p) (w : W) : 0 ≤ H p v w := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (sum_nonneg fun _ _ ↦ MvPolynomial.logHeight_nonneg _))
  apply uniform_one_coordinate_of_bounded_dimension_descent State (fun _ v ↦ ∑ j,(v j).dim)
    (fun _ v ↦ pointedProductSize v) (fun p w j ↦ (a w j : ℝ)^2*h p j) Δ H hΔ hn sep hsep
  intro U
  let c := Fintype.card σ
  let Shapes := {z : (I → Fin (c+1)) × (I → Fin (c+1)) × (I → Fin (U+1)) //
    (∀ j, 0 < (z.1 j).val) ∧ (∀ j, (z.2.1 j).val+((z.1 j).val+1) = c)}
  have sh (z : Shapes) := positive (fun j ↦ (z.val.1 j).val)
    (fun j ↦ (z.val.2.1 j).val) (fun j ↦ (z.val.2.2 j).val) U z.property.1 z.property.2
  choose g L A B hA hB cut using sh
  obtain ⟨gmax,hg⟩ := Finite.bddAbove_range g
  obtain ⟨lmax,hl⟩ := Finite.bddAbove_range L
  obtain ⟨amax,ha⟩ := Finite.bddAbove_range A
  obtain ⟨bmax,hb⟩ := Finite.bddAbove_range B
  obtain ⟨E,hE,hEnd⟩ := terminal U
  let B' := max E bmax
  have hB' : 0 ≤ B' := hE.trans (le_max_left ..)
  obtain ⟨V,K,hK,hs⟩ := exists_uniform_pointed_product_replacement idx X i hi U lmax B' hB'
  refine ⟨gmax,V,max 0 amax,B',K,le_max_left ..,hB',hK,?_⟩
  intro p v w hsize hGap
  have hv := (pointedProductSize_le_iff v U).mp hsize
  by_cases hdim : ∀ j, 0 < (v j).dim
  · have hc (j : I) := (v j).codimension
    let z : Shapes := ⟨(fun j ↦ ⟨(v j).dim,by have := hc j; dsimp [c]; omega⟩,
      fun j ↦ ⟨(v j).codim,by have := hc j; dsimp [c]; omega⟩,
      fun j ↦ ⟨(v j).m,Nat.lt_succ_of_le (hv j).1⟩),hdim,hc⟩
    have Hlt := cut z p v w (fun _ ↦ ⟨rfl,rfl,rfl⟩) hsize (hsep (hg (Set.mem_range_self z)) hGap)
    have hBz : B z ≤ B' := (hb (Set.mem_range_self z)).trans (le_max_right ..)
    rcases Hlt with ⟨j,hj⟩ | ⟨j,t,Q,ht,htL,hQ,hp,hx,hCost⟩
    · left
      exact ⟨j,hj.trans (add_le_add (mul_le_mul_of_nonneg_right
        ((ha (Set.mem_range_self z)).trans (le_max_right ..)) (hΔ p w))
        (mul_le_mul_of_nonneg_right hBz (hn p v w)))⟩
    · right
      obtain ⟨v',hsmaller,hU,hH⟩ := hs (x p) v (a w) hv j (hdim j) t Q ht
        (htL.trans (hl (Set.mem_range_self z))) hQ hp hx
        (hCost.trans (mul_le_mul_of_nonneg_right hBz (hn p v w)))
      exact ⟨v',hsmaller,(pointedProductSize_le_iff v' V).mpr hU,hH⟩
  · push_neg at hdim
    obtain ⟨j,hj⟩ := hdim
    have he := hEnd p j (v j) (by omega) (hv j).1 (hv j).2.1
    have hsH : (a w j : ℝ)^2*(1+∑ b,((v j).equations b).logHeight) ≤ H p v w :=
      Finset.single_le_sum (f:=fun l ↦ (a w l : ℝ)^2*(1+∑ b,((v l).equations b).logHeight))
        (fun l _ ↦ mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one
          (sum_nonneg fun _ _ ↦ MvPolynomial.logHeight_nonneg _))) (mem_univ j)
    left
    refine ⟨j,?_⟩
    calc
      _ ≤ (a w j : ℝ)^2*(E*(1+∑ b,((v j).equations b).logHeight)) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = E*((a w j : ℝ)^2*(1+∑ b,((v j).equations b).logHeight)) := by ring
      _ ≤ E*H p v w := mul_le_mul_of_nonneg_left hsH hE
      _ ≤ B'*H p v w := mul_le_mul_of_nonneg_right (le_max_left ..) (hn p v w)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (le_max_left ..) (hΔ p w))

end GonalityDensity

#print axioms GonalityDensity.one_coordinate_of_pointed_projective_cut_alternative
