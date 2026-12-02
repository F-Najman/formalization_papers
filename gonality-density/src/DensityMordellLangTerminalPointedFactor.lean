import DensityMordellLangPointedDescentFactor
import DensityMordellLangProjectiveZeroLocus
import DensityMordellLangActualProjectiveHeight

/-! # The common rational tuple during projective descent -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry TopologicalSpace
open MvPolynomial Finset

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace GonalityDensity
universe u

variable {k σ : Type u} [Field k] [NumberField k] [Fintype σ] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => MvPolynomial.homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over S)

/-- The actual abelian coordinates of the original rational point solve
all homogeneous equations of its selected lifted component. -/
theorem pointedFactor_abelian_coordinates_vanish
    {J : AbelianVariety k} (D : AbelianProjectiveHeightData J) {X : Over S} (e : X ⟶ J.toOver)
    {N : ℕ} (idx : Fin (N+1) ≃ D.index) (x : U ⟶ X) :
    letI := D.finiteIndex
    ∀ v : PointedProjectiveFactor idx X (e.left ≫ D.embedding) x.left,
      ∀ f ∈ v.p.asHomogeneousIdeal.toIdeal, aeval (D.coordinates (Additive.ofMul (x ≫ e))) f = 0 := by
  let := D.finiteIndex
  intro v
  let pt := Additive.ofMul (x ≫ e)
  apply projectiveFactor_equations_vanish_at_point v.p (D.coordinates pt) (D.coordinates_nonzero pt)
  rw [polynomialProjectivePointOver_self,D.representsPoint,← v.image]
  refine ⟨v.y (IsLocalRing.closedPoint k),?_⟩
  change D.embedding (e.left ((v.y ≫ v.incl.left) _)) = _
  rw [v.lift_point]
  rfl

/-- A terminal factor bounds the height of the actual abelian point uniformly
over every presentation with the indicated degree and equation-count caps. -/
theorem exists_terminal_pointedFactor_height_bound
    {J : AbelianVariety k} (D : AbelianProjectiveHeightData J) {X : Over S} (e : X ⟶ J.toOver)
    {N : ℕ} (idx : Fin (N+1) ≃ D.index) (m₀ D₀ : ℕ) :
    letI := D.finiteIndex
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : U ⟶ X)
      (v : PointedProjectiveFactor idx X (e.left ≫ D.embedding) x.left),
      v.dim = 0 → v.m ≤ m₀ → v.degreeCap ≤ D₀ →
      D.pointHeight (x ≫ e) ≤ B*(1+∑ j,(v.equations j).logHeight) := by
  classical
  let := D.finiteIndex
  have aux (l : Fin (m₀+1)) :=
    exists_height_bound_for_terminal_point_of_equiv (k:=k) (ι:=Fin l.val) idx D₀
  choose b hb h using aux
  obtain ⟨B,hB⟩ := Finite.bddAbove_range b
  refine ⟨max 0 B,le_max_left ..,?_⟩
  intro x v hd hm hD
  let l : Fin (m₀+1) := ⟨v.m,by omega⟩
  have hc : v.codim = N := by
    have hh := v.codimension
    have hh' := Fintype.card_congr idx
    simp only [hd,Fintype.card_fin] at hh hh'
    omega
  have H := h l v.equations (fun j ↦ (v.degree_le j).imp fun d z ↦ ⟨z.1.trans hD,z.2⟩)
    (fun p hp ↦ ((v.pure_height p hp).trans (by rw [hc])).ge)
    (D.coordinates (Additive.ofMul (x ≫ e))) (D.coordinates_nonzero _)
    (fun j ↦ pointedFactor_abelian_coordinates_vanish D e idx x v _
      (v.minimal.le (Ideal.subset_span (Set.mem_range_self j))))
  refine H.trans (mul_le_mul_of_nonneg_right ((hB (Set.mem_range_self l)).trans (le_max_right ..)) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ MvPolynomial.logHeight_nonneg _)

end GonalityDensity

#print axioms GonalityDensity.exists_terminal_pointedFactor_height_bound
