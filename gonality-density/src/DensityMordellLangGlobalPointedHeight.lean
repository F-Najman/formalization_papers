import DensityMordellLangUniformPointedDescent
import DensityMordellLangTerminalPointedFactor
import DensityMordellLangDyadicCoordinateVojta

/-! # The global dyadic height inequality from proper cuts on pointed factors -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry TopologicalSpace MvPolynomial Finset

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "S" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over S)

def dyadicRayWeight {I : Type*} (r : I → ℕ) (j : I) : ℕ := 2 ^ r j

def dyadicRaySeparated {n : ℕ} (g : ℕ) (r : Fin (n+1) → ℕ) : Prop :=
  ∀ j : Fin n, (g : ℝ) ≤ (dyadicRayWeight r j.castSucc : ℝ) / dyadicRayWeight r j.succ

/-- Only the positive-dimensional tuples of fixed presentation size enter the
local auxiliary-section argument. The separation threshold and all constants
are chosen before any tuple of points or weights. -/
def PositivePointedProfileCut (D : AbelianProjectiveHeightData J) {N : ℕ}
    (idx : Fin (N+1) ≃ D.index) {X : Over S} (e : X ⟶ J.toOver) {n : ℕ}
    (O : (∏ᶜ fun _ : Fin (n+1) ↦ X).left.Opens) : Prop :=
  letI := D.finiteIndex
  let Y (_ : Fin (n+1)) := X
  let i := e.left ≫ D.embedding
  ∀ (dim codim m : Fin (n+1) → ℕ) (bound : ℕ),
    (∀ j, 0 < dim j) → (∀ j, codim j + (dim j+1) = Fintype.card D.index) →
    ∃ (g L : ℕ) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (p : U ⟶ ∏ᶜ Y), rationalSectionValue p ∈ O →
    let x (j : Fin (n+1)) := p ≫ Pi.π Y j
    ∀ (v : ∀ j, PointedProjectiveFactor idx X i (x j).left)
      (r : Fin (n+1) → ℕ),
      (∀ j, (v j).dim = dim j ∧ (v j).codim = codim j ∧ (v j).m = m j) →
      pointedProductSize v ≤ bound → dyadicRaySeparated g r →
      let w := dyadicRayWeight r
      let H := pointedProductBudget v w
      let Δ := rationalAbelianProductHeight D.pointHeight (p ≫ weightedAbelianDifference (fun _ ↦ e) w)
      (∃ j, (w j : ℝ)^2*D.pointHeight (x j ≫ e) ≤ A*Δ+B*H) ∨
        ∃ (j : Fin (n+1)) (t : ℕ) (Q : MvPolynomial D.index k), 0 < t ∧ t ≤ L ∧ Q.IsHomogeneous t ∧
          Q ∉ (v j).p.asHomogeneousIdeal ∧ Q ∈ (i ((x j).left (IsLocalRing.closedPoint k))).asHomogeneousIdeal ∧
          (w j : ℝ)^2*Q.logHeight ≤ B*H

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Uniform arithmetic descent on the actual abelian embedding. Its initial
equations and heights are fixed before the common open's rational point, and
every intermediate cut retains that point. -/
theorem rationalDyadicOneCoordinate_of_positivePointedProfileCut
    (D : AbelianProjectiveHeightData J) {N : ℕ} (idx : Fin (N+1) ≃ D.index)
    {X : Over S} [IsIntegral X.left] (e : X ⟶ J.toOver) [IsClosedImmersion e.left]
    {n : ℕ} (hn : 0 < n) (O : (∏ᶜ fun _ : Fin (n+1) ↦ X).left.Opens)
    (hO : (O : Set ((∏ᶜ fun _ : Fin (n+1) ↦ X).left)).Nonempty) (pos : PositivePointedProfileCut D idx e O) :
    RationalAbelianDyadicOneCoordinateHeightBound e D.pointHeight := by
  classical
  let := D.finiteIndex
  let := D.nontrivialIndex
  let := D.closedEmbedding
  let Y (_ : Fin (n+1)) := X
  let i := e.left ≫ D.embedding
  let P := {p : U ⟶ ∏ᶜ Y // rationalSectionValue p ∈ O}
  let x (p : P) (j : Fin (n+1)) : U ⟶ X := p.val ≫ Pi.π Y j
  let height (p : P) (j : Fin (n+1)) := D.pointHeight (x p j ≫ e)
  let delta (p : P) (r : Fin (n+1) → ℕ) :=
    rationalAbelianProductHeight D.pointHeight (p.val ≫ weightedAbelianDifference (fun _ ↦ e) (dyadicRayWeight r))
  have hi : i ≫ Proj.toSpecCoeff (homogeneousSubmodule D.index k) = X.hom := by
    rw [Category.assoc,D.overBase,Over.w]
  have hDelta (p : P) (w : Fin (n+1) → ℕ) : 0 ≤ delta p w :=
    Finset.sum_nonneg fun _ _ ↦ Height.logHeight_nonneg _
  have hmono {g g' : ℕ} {w : Fin (n+1) → ℕ} (hh : g ≤ g') (hr : dyadicRaySeparated g' w) :
      dyadicRaySeparated g w := fun j ↦ (Nat.cast_le.mpr hh).trans (hr j)
  have he (bound : ℕ) := exists_terminal_pointedFactor_height_bound D e idx bound bound
  obtain ⟨m₀,D₀,d₀,cap,H,init⟩ := exists_initial_projective_descent_factor idx X i hi
  let size := max m₀ (max D₀ cap)
  let depth := (n+1)*d₀
  obtain ⟨g,A,B,hA,hB,finish⟩ :=
    one_coordinate_of_pointed_projective_cut_alternative idx X i hi (fun p j ↦ (x p j).left)
      dyadicRayWeight height delta hDelta dyadicRaySeparated (fun hh hr ↦ hmono hh hr)
      (fun bound ↦ by
        obtain ⟨E,hE,hEnd⟩ := he bound
        exact ⟨E,hE,fun p j ↦ hEnd (x p j)⟩)
      (fun dim codim m b hd hc ↦ by
        obtain ⟨g,L,A,B,hA,hB,step⟩ := pos dim codim m b hd hc
        exact ⟨g,L,A,B,hA,hB,fun p ↦ step p.val p.property⟩)
      depth size
  refine ⟨n,g,A,B*(1+max 0 H),hn,hA,mul_nonneg hB (by positivity),O,O.isOpen,hO,?_⟩
  intro p hp a _ ha hRatio
  choose r hr using ha
  have hw : dyadicRayWeight r = a := funext fun j ↦ (hr j).symm
  let p' : P := ⟨p,hp⟩
  choose v hm hd hdim hc heq using fun j ↦ init (x p' j).left
  have hdTotal : (∑ j,(v j).dim) ≤ depth := by simp [hdim,depth]
  have hs : pointedProductSize v ≤ size := (pointedProductSize_le_iff v _).mpr (fun j ↦ by
    simp only [hm,hd,hc]; exact ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩)
  have hg : dyadicRaySeparated g r := by simpa only [dyadicRaySeparated,hw] using hRatio
  obtain ⟨j,hj⟩ := finish p' v r hdTotal hs hg
  have heH : pointedProductBudget v (dyadicRayWeight r) = (1+H)*∑ j,(a j : ℝ)^2 := by
    rw [hw]
    simp only [pointedProductBudget,heq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hDelta' : delta p' r = rationalAbelianProductHeight D.pointHeight
      (p ≫ weightedAbelianDifference (fun _ ↦ e) a) := by dsimp only [delta,p']; rw [hw]
  rw [hDelta',heH,hw] at hj
  refine ⟨j,hj.trans (add_le_add_right ?_ _)⟩
  rw [← mul_assoc]
  gcongr
  exact le_max_right _ _

end GonalityDensity

#print axioms GonalityDensity.rationalDyadicOneCoordinate_of_positivePointedProfileCut
