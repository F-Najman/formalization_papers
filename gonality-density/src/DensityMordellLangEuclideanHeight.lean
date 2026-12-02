import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.End.InvertibleTwo
import TauCeti.LinearAlgebra.Matrix.PosDef.Northcott
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram

/-!
# Euclidean realization of a canonical quadratic height

The bilinear pairing descends through torsion. Northcott finiteness gives
positive definiteness over the reals, and the Cholesky factor realizes
the height as a squared Euclidean norm.
-/

open scoped Matrix InnerProductSpace

namespace GonalityDensity

noncomputable section

variable {G : Type*} [AddCommGroup G]

private abbrev ModTorsion := G ⧸ Submodule.torsion ℤ G

private abbrev heightPairing (Q : QuadraticMap ℤ G ℝ) :=
  QuadraticMap.associated' Q

private theorem torsion_le_ker_heightPairing (Q : QuadraticMap ℤ G ℝ) :
    Submodule.torsion ℤ G ≤ (heightPairing Q).ker := by
  intro x hx
  have hx' : IsOfFinAddOrder x := by
    rwa [← AddCommGroup.mem_torsion, ← Submodule.torsion_int]
  apply LinearMap.ext
  intro y
  exact (((heightPairing Q).flip y).toAddMonoidHom.isOfFinAddOrder hx').eq_zero'

private def quotientHeightPairing (Q : QuadraticMap ℤ G ℝ) :
    LinearMap.BilinMap ℤ (ModTorsion (G := G)) ℝ :=
  LinearMap.IsRefl.liftQ₂ (heightPairing Q) (Submodule.torsion ℤ G)
    (fun x y h => (QuadraticMap.associated_isSymm ℤ Q y x).trans h)
    (torsion_le_ker_heightPairing Q)

@[simp]
private theorem quotientHeightPairing_mk (Q : QuadraticMap ℤ G ℝ) (x y : G) :
    quotientHeightPairing Q (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      heightPairing Q x y := by
  simp [quotientHeightPairing]

private theorem quotientHeightPairing_comm (Q : QuadraticMap ℤ G ℝ)
    (x y : ModTorsion (G := G)) :
    quotientHeightPairing Q x y = quotientHeightPairing Q y x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      simpa only [quotientHeightPairing_mk] using QuadraticMap.associated_isSymm ℤ Q x y

private theorem northcott_quotientHeightPairing (Q : QuadraticMap ℤ G ℝ) [Northcott Q] :
    Northcott (fun x : ModTorsion (G := G) => quotientHeightPairing Q x x) := by
  constructor
  intro C
  refine ((Northcott.finite_le (h := Q) C).image
    (Submodule.Quotient.mk (p := Submodule.torsion ℤ G))).subset ?_
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    exact ⟨x, by simpa only [Set.mem_ofPred_eq, quotientHeightPairing_mk,
      QuadraticMap.associated_eq_self_apply ℤ Q] using hx, rfl⟩

private abbrev realCoordinates {ι : Type*} (z : ι → ℤ) : ι → ℝ := fun i => z i

private def heightGram (Q : QuadraticMap ℤ G ℝ) {ι : Type*}
    (b : Module.Basis ι ℤ (ModTorsion (G := G))) : Matrix ι ι ℝ :=
  LinearMap.toMatrix₂Aux ℤ b b (quotientHeightPairing Q)

private theorem heightGram_apply_bilin (Q : QuadraticMap ℤ G ℝ) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ (ModTorsion (G := G))) (z w : ι → ℤ) :
    realCoordinates z ⬝ᵥ heightGram Q b *ᵥ realCoordinates w =
      quotientHeightPairing Q (b.equivFun.symm z) (b.equivFun.symm w) := by
  classical
  rw [← LinearMap.sum_repr_mul_repr_mul b b (b.equivFun.symm z) (b.equivFun.symm w)]
  simp [heightGram, realCoordinates, Finsupp.sum_fintype, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finsupp.single_apply, mul_comm, mul_left_comm]

private theorem posDef_heightGram (Q : QuadraticMap ℤ G ℝ) [Northcott Q]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ (ModTorsion (G := G))) :
    (heightGram Q b).PosDef := by
  have hSymm : (heightGram Q b).IsSymm := by
    ext i j
    exact quotientHeightPairing_comm Q _ _
  apply hSymm.posDef_of_northcott
  constructor
  intro C
  simp_rw [heightGram_apply_bilin]
  let := northcott_quotientHeightPairing Q
  exact (Northcott.finite_le (h := fun x => quotientHeightPairing Q x x) C).preimage
    b.equivFun.symm.injective.injOn

/-- A Northcott quadratic height on a finitely generated abelian group is
the square of the norm of an additive map to a finite-dimensional Euclidean
space. The map also recovers the associated pairing. -/
theorem exists_euclideanRealization_of_northcottQuadratic [Module.Finite ℤ G]
    (Q : QuadraticMap ℤ G ℝ) [Northcott Q] :
    ∃ (n : ℕ) (v : G →+ EuclideanSpace ℝ (Fin n)),
      (∀ x y, ⟪v x, v y⟫_ℝ = QuadraticMap.associated' Q x y) ∧
      (∀ x, ‖v x‖ ^ 2 = Q x) := by
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := ModTorsion (G := G))
  obtain ⟨T, _, _, hT⟩ := (posDef_heightGram Q b).exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hT' : Tᵀ * T = heightGram Q b := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hT
  let quot : G →ₗ[ℤ] ModTorsion (G := G) := (Submodule.torsion ℤ G).mkQ
  let coords (x : G) : Fin n → ℝ := realCoordinates (b.equivFun (quot x))
  let v : G →+ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => WithLp.toLp 2 (T *ᵥ coords x)
      map_zero' := by
        have hz : coords 0 = 0 := by
          funext i
          simp [coords, realCoordinates]
        change WithLp.toLp 2 (T *ᵥ coords 0) = 0
        rw [hz, Matrix.mulVec_zero, WithLp.toLp_zero]
      map_add' := fun x y => by
        have h : coords (x + y) = coords x + coords y := by
          funext i
          simp [coords, realCoordinates]
        change WithLp.toLp 2 (T *ᵥ coords (x + y)) =
          WithLp.toLp 2 (T *ᵥ coords x) + WithLp.toLp 2 (T *ᵥ coords y)
        rw [h, Matrix.mulVec_add, WithLp.toLp_add] }
  have hInner (x y : G) : ⟪v x, v y⟫_ℝ = heightPairing Q x y := by
    have hGram := heightGram_apply_bilin Q b (b.equivFun (quot x)) (b.equivFun (quot y))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hGram
    change ⟪WithLp.toLp 2 (T *ᵥ coords x), WithLp.toLp 2 (T *ᵥ coords y)⟫_ℝ = _
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial,
      ← Matrix.dotProduct_transpose_mulVec T (coords x) (T *ᵥ coords y),
      Matrix.mulVec_mulVec, hT']
    exact hGram.trans (quotientHeightPairing_mk Q x y)
  exact ⟨n, v, hInner, fun x => by
    rw [← real_inner_self_eq_norm_sq, hInner, QuadraticMap.associated_eq_self_apply ℤ Q]⟩

section Directions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit direction of a real inner-product vector, with zero sent to zero. -/
def normalizedHeightDirection (x : E) : E := (‖x‖⁻¹ : ℝ) • x

theorem norm_normalizedHeightDirection_eq_one {x : E} (hx : x ≠ 0) :
    ‖normalizedHeightDirection x‖ = 1 := by
  rw [normalizedHeightDirection, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem normalizedHeightDirection_mem_closedBall (x : E) :
    normalizedHeightDirection x ∈ Metric.closedBall (0 : E) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx : x = 0
  · subst x
    simp [normalizedHeightDirection]
  · rw [norm_normalizedHeightDirection_eq_one hx]

/-- Two nonzero vectors in one ball of sufficiently small unit directions
satisfy the angle condition of the weighted Vojta estimate. -/
theorem vojta_angle_of_mem_normalizedHeightDirection_ball {x y z : E} {c : ℝ}
    (hc : 0 < c) (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : normalizedHeightDirection x ∈ Metric.ball z (Real.sqrt (2 / c) / 2))
    (hY : normalizedHeightDirection y ∈ Metric.ball z (Real.sqrt (2 / c) / 2)) :
    (1 - 1 / c) * ‖x‖ * ‖y‖ ≤ ⟪x, y⟫_ℝ := by
  let u := normalizedHeightDirection x
  let v := normalizedHeightDirection y
  have hU : ‖u‖ = 1 := norm_normalizedHeightDirection_eq_one hx
  have hV : ‖v‖ = 1 := norm_normalizedHeightDirection_eq_one hy
  have hdist : ‖u - v‖ ≤ Real.sqrt (2 / c) := by
    rw [← dist_eq_norm]
    have hX' : dist u z < Real.sqrt (2 / c) / 2 := hX
    have hY' : dist v z < Real.sqrt (2 / c) / 2 := hY
    have h := dist_triangle u z v
    rw [dist_comm z v] at h
    linarith only [h, hX', hY']
  have hs : ‖u - v‖ ^ 2 ≤ 2 / c := by
    rw [← Real.sq_sqrt (div_nonneg two_pos.le hc.le)]
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [norm_sub_sq_real, hU, hV] at hs
  have hNormAngle : 1 - 1 / c ≤ ⟪u, v⟫_ℝ := by
    rw [show (2 : ℝ) / c = 2 * (1 / c) by ring] at hs
    linarith only [hs]
  have hInner : ⟪u, v⟫_ℝ = ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := by
    dsimp only [u, v, normalizedHeightDirection]
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]
  rw [hInner] at hNormAngle
  have hPos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  simpa only [mul_assoc] using (le_div_iff₀ hPos).mp hNormAngle

end Directions

end
end GonalityDensity

#print axioms GonalityDensity.exists_euclideanRealization_of_northcottQuadratic
#print axioms GonalityDensity.vojta_angle_of_mem_normalizedHeightDirection_ball
