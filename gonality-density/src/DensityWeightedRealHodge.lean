import DensityWeightedIntersection
import DensitySurfaceHodgeEuler
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Real extension of the surface Hodge inequality

An integral nonpositive bilinear form stays nonpositive on real scalar extension.
Together with the integral surface Hodge theorem, this gives nonpositivity on
the orthogonal complement of any positive numerical class in a weighted pairing.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace GonalityDensity

noncomputable section

private theorem positive_commonDenominator {ι : Type*} [Fintype ι] (r : ι → ℚ) :
    ∃ (d : ℕ) (z : ι → ℤ), 0 < d ∧ ∀ i, (d : ℝ) * (r i : ℝ) = (z i : ℝ) := by
  classical
  let d := ∏ j, (r j).den
  let z (i : ι) : ℤ := (r i).num * (∏ j ∈ Finset.univ.erase i, (r j).den : ℕ)
  refine ⟨d, z, Finset.prod_pos (fun i _ ↦ (r i).den_pos), fun i ↦ ?_⟩
  have hd : d = (r i).den * ∏ j ∈ Finset.univ.erase i, (r j).den := by
    exact (Finset.mul_prod_erase Finset.univ (fun j ↦ (r j).den) (Finset.mem_univ i)).symm
  rw [hd, Nat.cast_mul, Rat.cast_def]
  simp only [z, Int.cast_mul, Int.cast_natCast]
  have hn : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
  field_simp

/-- The real scalar extension of an integer bilinear form that is nonpositive on
the diagonal is nonpositive on the diagonal. Only finitely many tensor coordinates
are needed for each vector. -/
theorem bilinForm_baseChange_real_nonpos {M : Type*} [AddCommGroup M]
    (B : LinearMap.BilinForm ℤ M) (hnon : ∀ m, B m m ≤ 0) (x : ℝ ⊗[ℤ] M) :
    B.baseChange ℝ x x ≤ 0 := by
  classical
  obtain ⟨n, c, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  let e := TensorProduct.mk ℤ ℝ M (1 : ℝ)
  let v (a : Fin n → ℝ) := ∑ i, a i • e (m i)
  let P (a : Fin n → ℝ) := B.baseChange ℝ (v a) (v a)
  have he (s : ℝ) (p : M) : s • e p = s ⊗ₜ[ℤ] p :=
    (TensorProduct.tmul_eq_smul_one_tmul _ _).symm
  have hpoly : P = fun a ↦ ∑ i, a i * ∑ j, a j * B.baseChange ℝ (e (m j)) (e (m i)) := by
    funext a
    simp only [P, v, LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  have hcont : Continuous P := by
    rw [hpoly]
    refine continuous_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ ↦ ?_)
    refine Continuous.mul (continuous_apply i) ?_
    refine continuous_finsetSum (Finset.univ : Finset (Fin n)) (fun j _ ↦ ?_)
    exact Continuous.mul (continuous_apply j) continuous_const
  have hRat (r : Fin n → ℚ) : P (fun i ↦ (r i : ℝ)) ≤ 0 := by
    obtain ⟨d, z, hd, hz⟩ := positive_commonDenominator r
    let m' := ∑ i, z i • m i
    have hscale : (d : ℝ) • v (fun i ↦ (r i : ℝ)) = e m' := by
      simp only [v, m', Finset.smul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, hz, map_zsmul, Int.cast_smul_eq_zsmul]
    have hSM : B.baseChange ℝ (e m') (e m') ≤ 0 := by
      simpa [e, LinearMap.BilinForm.baseChange_tmul, zsmul_eq_mul] using
        (show ((B m' m' : ℤ) : ℝ) ≤ 0 from by exact_mod_cast hnon m')
    rw [← hscale, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at hSM
    by_contra! hpos
    exact (not_lt_of_ge hSM) (mul_pos (Nat.cast_pos.mpr hd) (mul_pos (Nat.cast_pos.mpr hd) hpos))
  have hDense : DenseRange (Pi.map fun _ : Fin n ↦ ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  have hReal : P c ≤ 0 :=
    hDense.induction_on c (isClosed_le hcont continuous_const) hRat
  simpa only [P, v, he] using hReal

/-- Integral Hodge nonpositivity relative to a positive class implies real Hodge
nonpositivity relative to its real image. -/
theorem bilinForm_real_nonpos_orthogonal_of_integral {M : Type*} [AddCommGroup M]
    (B : LinearMap.BilinForm ℤ M) (hSymm : B.IsSymm) (h : M) (hpos : 0 < B h h)
    (hnon : ∀ m, B m h = 0 → B m m ≤ 0)
    (x : ℝ ⊗[ℤ] M)
    (hx : B.baseChange ℝ x ((1 : ℝ) ⊗ₜ[ℤ] h) = 0) :
    B.baseChange ℝ x x ≤ 0 := by
  let Q : LinearMap.BilinForm ℤ M := LinearMap.mk₂ ℤ
    (fun a b ↦ B h h * B a b - B a h * B b h)
    (by intro a b c; simp only [LinearMap.BilinForm.add_left]; ring)
    (by intro r a b; simp only [LinearMap.BilinForm.smul_left, smul_eq_mul]; ring)
    (by intro a b c; simp only [LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_left]; ring)
    (by intro r a b; simp only [LinearMap.BilinForm.smul_right,
      LinearMap.BilinForm.smul_left, smul_eq_mul]; ring)
  have hQ (m : M) : Q m m ≤ 0 := by
    let z := (B h h) • m - (B m h) • h
    have horth : B z h = 0 := by
      simp only [z, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left]
      ring
    have hn := hnon z horth
    have hpoly : B z z = B h h * Q m m := by
      simp only [z, Q, LinearMap.mk₂_apply, LinearMap.BilinForm.sub_left,
        LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_right, hSymm.eq h m]
      ring
    rw [hpoly] at hn
    by_contra! hm
    exact (not_lt_of_ge hn) (mul_pos hpos hm)
  have hcompare (a b : ℝ ⊗[ℤ] M) :
      Q.baseChange ℝ a b =
        (B h h : ℝ) * B.baseChange ℝ a b -
        B.baseChange ℝ a ((1 : ℝ) ⊗ₜ[ℤ] h) * B.baseChange ℝ b ((1 : ℝ) ⊗ₜ[ℤ] h) := by
    induction a using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [LinearMap.BilinForm.add_left, hu, hv]
      ring
    | tmul r m =>
      induction b using TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_left, hu, hv]
        ring
      | tmul s n =>
        simp only [LinearMap.BilinForm.baseChange_tmul, Q, LinearMap.mk₂_apply,
          zsmul_eq_mul, Int.cast_sub, Int.cast_mul]
        ring
  have hn := bilinForm_baseChange_real_nonpos Q hQ x
  rw [hcompare, hx, mul_zero, sub_zero] at hn
  have hp : 0 < ((B h h : ℤ) : ℝ) := by exact_mod_cast hpos
  by_contra! hh
  exact (not_lt_of_ge hn) (mul_pos hp hh)

/-- One positive direction with nonpositive orthogonal complement suffices for the
orthogonal complement of every positive direction. -/
theorem realBilinForm_nonpos_orthogonal_of_positive {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hSymm : B.IsSymm) {h t x : E}
    (hnon : ∀ v, B v h = 0 → B v v ≤ 0)
    (ht : 0 < B t t) (hx : B x t = 0) : B x x ≤ 0 := by
  by_contra! hxx
  have hth : B t h ≠ 0 := fun hz ↦ (not_lt_of_ge (hnon t hz)) ht
  let y := B t h • x - B x h • t
  have hOrth : B y h = 0 := by
    simp only [y, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left]
    ring
  have hnonY := hnon y hOrth
  have he : B y y = (B t h)^2 * B x x + (B x h)^2 * B t t := by
    simp only [y, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hSymm.eq t x, hx]
    ring
  rw [he] at hnonY
  have h₁ := mul_pos (sq_pos_of_ne_zero hth) hxx
  have h₂ := mul_nonneg (sq_nonneg (B x h)) ht.le
  exact (not_lt_of_ge hnonY) (add_pos_of_pos_of_nonneg h₁ h₂)

section Surface

open Scheme.IdealSheafData
open TauCeti

universe u

variable (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [Y.IsProjectiveOver k]

/-- The very ample Cartier polarization used to prove Hodge nonpositivity
has positive self-intersection, by its positive degree on the smooth section. -/
theorem surface_hyperplane_self_intersection_pos
    {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k))]
    [GeometricallyConnected (I.subscheme ↘ Spec (.of k))]
    (M : Type u) [AddCommMonoid M] [Module k M] [Module.Finite k M]
    (s : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)) [IsClosedImmersion s]
    (hIclass : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      LineBundleClass.pullback s (LineBundleClass.mk (symmetricProjectiveTwistingLine k M 1))) :
    0 < Chow.classIntersectionNumber k Y (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  let H := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  let : I.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : Smooth (I.subscheme ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral (I.subscheme ↘ Spec (.of k)) := inferInstance
  have : IsIntegral I.subscheme := GeometricallyIntegral.isIntegral_of_subsingleton (I.subscheme ↘ Spec (.of k))
  have hdim : topologicalKrullDim I.subscheme = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (I.subscheme ↘ Spec (.of k))
  have : I.subscheme.IsCurveOver k := ⟨hdim⟩
  have : Nontrivial I.subscheme := Scheme.IsCurveOver.nontrivial k I.subscheme
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim.le
  have hAmple : H.IsAmple := by
    change ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹).IsAmple
    rw [hIclass]
    exact (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k M (by decide : 0 < (1 : ℕ))).pullback s
  change 0 < Chow.classIntersectionNumber k Y _ H
  rw [Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdim.le,
    LineBundleClass.intersectionNumber_def]
  exact (hAmple.pullback I.subschemeι).eulerDegree_pos k

variable [IsIntegral Y] [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
  [IsNoetherian Y] [IsNormalScheme Y]

/-- In the real Picard pairing of a smooth-hyperplane surface, the orthogonal
complement of every positive real reference class is nonpositive. -/
theorem realSurface_hodge_nonpos_of_smooth_hyperplane
    (hY : topologicalKrullDim Y = 2)
    {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k))]
    [GeometricallyConnected (I.subscheme ↘ Spec (.of k))]
    (M : Type u) [AddCommMonoid M] [Module k M] [Module.Finite k M]
    (s : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)) [IsClosedImmersion s]
    (hIclass : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      LineBundleClass.pullback s (LineBundleClass.mk (symmetricProjectiveTwistingLine k M 1)))
    {T P : RealPicard Y} (hT : 0 < realSurfaceIntersectionForm (k := k) hY.le T T)
    (hOrth : realSurfaceIntersectionForm (k := k) hY.le P T = 0) :
    realSurfaceIntersectionForm (k := k) hY.le P P ≤ 0 := by
  let B := Chow.classIntersectionForm k hY.le
  let H := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  let S := Additive.ofMul H
  have hSymm : B.IsSymm := Chow.classIntersectionForm_isSymm k hY.le
  have hpos : 0 < B S S :=
    (Chow.classIntersectionForm_apply k hY.le S S).symm ▸
      surface_hyperplane_self_intersection_pos k hI M s hIclass
  have hInt (L : Additive (LineBundleClass Y)) (hL : B L S = 0) : B L L ≤ 0 := by
    simp only [B, Chow.classIntersectionForm_apply, S, toMul_ofMul] at hL ⊢
    exact surface_hodge_nonpos_of_smooth_hyperplane k hY.le hY hI M s hIclass L.toMul hL
  have hSymmR : (B.baseChange ℝ).IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr
      (LinearMap.BilinForm.IsSymm.baseChange (B₂ := B) ℝ (LinearMap.BilinForm.isSymm_iff.mp hSymm))
  exact realBilinForm_nonpos_orthogonal_of_positive (B.baseChange ℝ) hSymmR
    (fun v hv ↦ bilinForm_real_nonpos_orthogonal_of_integral B hSymm S hpos hInt v hv) hT hOrth

/-- Hodge nonpositivity transfers to the actual weighted real Picard intersection
pairing by restriction to its surface section. -/
theorem realSliced_hodge_nonpos_of_smooth_hyperplane
    {X : Scheme.{u}} (j : Y ⟶ X) (hY : topologicalKrullDim Y = 2)
    {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k))]
    [GeometricallyConnected (I.subscheme ↘ Spec (.of k))]
    (M : Type u) [AddCommMonoid M] [Module k M] [Module.Finite k M]
    (s : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)) [IsClosedImmersion s]
    (hIclass : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      LineBundleClass.pullback s (LineBundleClass.mk (symmetricProjectiveTwistingLine k M 1)))
    {T P : RealPicard X} (hT : 0 < realSlicedIntersectionForm k j hY.le T T)
    (hOrth : realSlicedIntersectionForm k j hY.le P T = 0) :
    realSlicedIntersectionForm k j hY.le P P ≤ 0 :=
  realSurface_hodge_nonpos_of_smooth_hyperplane k hY hI M s hIclass hT hOrth

end Surface

end

end GonalityDensity

#print axioms GonalityDensity.bilinForm_baseChange_real_nonpos
#print axioms GonalityDensity.bilinForm_real_nonpos_orthogonal_of_integral

#print axioms GonalityDensity.realBilinForm_nonpos_orthogonal_of_positive

#print axioms GonalityDensity.surface_hyperplane_self_intersection_pos
#print axioms GonalityDensity.realSurface_hodge_nonpos_of_smooth_hyperplane
#print axioms GonalityDensity.realSliced_hodge_nonpos_of_smooth_hyperplane
