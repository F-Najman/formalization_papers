import DensityMordellLangActualFactorChartCoordinateModel
import DensityMordellLangProjectiveWordCompatibilityFamily

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Cube TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Finset Matrix Height Height.AdmissibleAbsValues
open scoped BigOperators MonObj

namespace GonalityDensity
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Uniform arithmetic row testing on the fixed affine factor charts.
The entries used in the test are the canonical native degree-one ratios
in the actual factor fields. -/
theorem exists_actualFactor_chartWordMatrix (D : AbelianProjectiveHeightData J)
    {n N : ℕ} (κ₀ : Fin (n+1) → Type u) [∀ i, Fintype (κ₀ i)] (r D₀ : Fin (n+1) → ℕ)  :
    ∃ B₀ : Fin (n+1) → ℝ, (∀ i, 0 ≤ B₀ i) ∧
      ∀ (X : Fin (n+1) → Over B) (e : ∀ i, X i ⟶ J.toOver)
    (idx : Fin (N+2) ≃ D.index) (c : Fin (n+1) → Fin (N+2))
    (U : ∀ i, (X i).left.Opens)
    (hU : ∀ i, U i = ((e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx)
      ⁻¹ᵁ standardFormChart (k := k) (c i))
    (hAff : ∀ i, IsAffineOpen (U i)),
      ∀ F₀ : ∀ i, κ₀ i → MvPolynomial D.index k,
      (∀ i j, ∃ d ≤ D₀ i, (F₀ i j).IsHomogeneous d) →
      (∀ i, ringKrullDim (MvPolynomial D.index k ⧸ Ideal.span (Set.range (F₀ i))) = r i) →
      ∀ (L : Fin (n+1) → Type u) [∀ i, Field (L i)] [∀ i, Algebra k (L i)]
        (ρ : ∀ i, Sec (X i).hom (U i) →ₐ[k] L i),
      let q (i : Fin (n+1)) := affineChartFieldPoint (hAff i) (ρ i).toRingHom
      let g (i : Fin (n+1)) := (e i).left ≫ D.embedding
      let prime (i : Fin (n+1)) := ((q i ≫ g i) (IsLocalRing.closedPoint (L i))).asHomogeneousIdeal.toIdeal
      (∀ i, Ideal.span (Set.range (F₀ i)) ≤ prime i) →
      (∀ i, ringKrullDim (MvPolynomial D.index k ⧸ prime i) = r i) →
      ∀ {I A W : Type u} [Fintype I] [Fintype A] [Fintype W],
      ∀ (a : ∀ i, A → List D.index) (w : ∀ i, W → List D.index) (d f : Fin (n+1) → ℕ),
      (∀ i j, (a i j).length = d i) → (∀ i j, (w i j).length = f i) →
      ∀ z : I → W → k,
      let K (i : Fin (n+1)) := CommAlgCat.of k (L i)
      let V (i : Fin (n+1)) (h : D.index) :=
        ρ i (((e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx).appLE
          _ (U i) (hU i).le (homogeneousFormChartRatio (c i)
            (projectiveCoordinatePower 1 (idx.symm h))))
      let val (i : Fin (n+1)) (u : List D.index) := (u.map (V i)).prod
      let num (t : A) := ∏ i, finFieldTensorInclude k (n+1) K i (val i (a i t))
      let word (t : W) := ∏ i, finFieldTensorInclude k (n+1) K i (val i (w i t))
      let frame (j : I) := ∑ t, z j t • word t
      ∃ (R : Type u) (_ : Fintype R) (M : Matrix R (I × A) k),
        (∀ l, Height.logHeight (M.row l) ≤ totalWeight k * Real.log (Nat.card (A × W)) +
          (∑ i, (d i+f i+2)*B₀ i*(1+∑ j, (F₀ i j).logHeight)) + logHeightAff (fun j : I × W ↦ z j.1 j.2)) ∧
        ∀ x : I × A → k, M *ᵥ x = 0 ↔ ∀ i j,
          (∑ t, x (i,t) • num t) * frame j = (∑ t, x (j,t) • num t) * frame i := by
  classical
  let := D.finiteIndex
  obtain ⟨B₀,hB,h⟩ := exists_uniform_projective_frame_cross_matrix_family
    (k := k) (fun _ => D.index) κ₀ r D₀
  refine ⟨B₀,hB,?_⟩
  intro X e idx c U hU hAff
  intro F₀ hF hID L _ _ ρ
  dsimp only
  intro hPrime hPD I A W _ _ _ a w d f hda hfw z
  have hh (i : Fin (n+1)) := exists_actualFactorChartCoordinateModel D
    (X i) (e i) idx (c i) (U i) (hU i) (hAff i) (ρ i)
  choose v hv hrep hNZ hV using hh
  have he (i : Fin (n+1)) :
      ((polynomialProjectivePointOver (k := k) (v i) (hv i)) (IsLocalRing.closedPoint (L i))).asHomogeneousIdeal.toIdeal =
        ((affineChartFieldPoint (hAff i) (ρ i).toRingHom ≫ (e i).left ≫ D.embedding)
          (IsLocalRing.closedPoint (L i))).asHomogeneousIdeal.toIdeal := by
    exact congrArg (fun q => (q (IsLocalRing.closedPoint (L i))).asHomogeneousIdeal.toIdeal) (hrep i).symm
  obtain ⟨R,hR,M,hH,hTest⟩ := h F₀ hF hID L v hv
    (fun i => by dsimp only; rw [he i]; exact hPrime i)
    (fun i => Eq.mpr (congrArg (fun p : Ideal (MvPolynomial D.index k) =>
      ringKrullDim (MvPolynomial D.index k ⧸ p) = (r i : WithBot (WithTop ℕ))) (he i)) (hPD i))
    (fun i => v i (idx (c i))) hNZ a w d f hda hfw z
  refine ⟨R,hR,M,hH,fun x => (hTest x).trans ?_⟩
  have heval (i : Fin (n+1)) (j : D.index) :
      ρ i (((e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx).appLE
        _ (U i) (hU i).le (homogeneousFormChartRatio (c i)
          (projectiveCoordinatePower 1 (idx.symm j)))) = v i j / v i (idx (c i)) := by
    simpa only [idx.apply_symm_apply] using hV i (idx.symm j)
  simp_rw [heval]

end GonalityDensity

#print axioms GonalityDensity.exists_actualFactor_chartWordMatrix
