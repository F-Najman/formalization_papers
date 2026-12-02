import DensityMordellLangProjectiveZeroLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Segre

/-! # Coordinates of the Segre embedding on rational points -/

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization MvPolynomial
open scoped TensorProduct

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] {ι σ : Type u}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "PGrad[" α "]" => MvPolynomial.homogeneousSubmodule α k
local notation "structureMap[" α "]" => Proj.toSpecCoeff PGrad[α]

private theorem degreeOne {α : Type u} (i : α) : (X i : MvPolynomial α k) ∈ (PGrad[α]) 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i)

private theorem irrelevant_eval {α : Type u} (v : α → k) (hv : v ≠ 0) :
    (HomogeneousIdeal.irrelevant (PGrad[α])).toIdeal.map (eval v) = ⊤ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hx : (X i : MvPolynomial α k) ∈ (HomogeneousIdeal.irrelevant (PGrad[α])).toIdeal := by
    rw [irrelevant_eq_span_X]
    exact Ideal.subset_span (Set.mem_range_self i)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (eval v) hx) (by
    simpa using isUnit_iff_ne_zero.mpr hi)

private def normalizedChartEval {α : Type u} (v : α → k) {i : α} (hi : v i = 1) :
    Away (PGrad[α]) (X i) →ₐ[k] k where
  toRingHom := Away.lift (PGrad[α]) (eval v)
    ((show eval v (X i) = 1 by simpa using hi) ▸ isUnit_one)
  commutes' a := by
    have he : eval v (X i) = 1 := by simpa using hi
    have h := DFunLike.congr_fun ((eval v).lift_comp_aeval_awayXRatio i he) (C a)
    change Away.lift PGrad[α] (eval v) _ (algebraMap k (Away PGrad[α] (X i)) a) = a
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_C, MvPolynomial.eval_C, Algebra.algebraMap_self] using h

private theorem normalizedChartEval_awayXRatio {α : Type u} (v : α → k) {i : α}
    (hi : v i = 1) (j : α) :
    normalizedChartEval v hi (TauCeti.MvPolynomial.awayXRatio i j) = v j := by
  have he : eval v (X i) = 1 := by simpa using hi
  have h := DFunLike.congr_fun ((eval v).lift_comp_aeval_awayXRatio i he) (X j)
  change Away.lift PGrad[α] (eval v) _ (TauCeti.MvPolynomial.awayXRatio i j) = _
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, MvPolynomial.eval_X] using h

private theorem polynomialProjectivePoint_eq_normalizedChart {α : Type u} (v : α → k)
    (hv : v ≠ 0) {i : α} (hi : v i = 1) :
    polynomialProjectivePoint v hv =
      Spec.map (CommRingCat.ofHom (normalizedChartEval v hi).toRingHom) ≫
        Proj.awayι (PGrad[α]) (X i) (degreeOne i) one_pos := by
  unfold polynomialProjectivePoint normalizedChartEval
  exact Proj.fromOfGlobalSections_Spec_eq_awayLift (eval v) (irrelevant_eval v hv)
    one_pos (degreeOne i) (by simp [hi])

set_option backward.isDefEq.respectTransparency false in
/-- The structural morphism of a polynomial projective point is the identity of the base field. -/
@[simp]
theorem polynomialProjectivePoint_comp_structureMap {α : Type u} (v : α → k) (hv : v ≠ 0) :
    polynomialProjectivePoint v hv ≫ structureMap[α] = 𝟙 _ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let w := (v i)⁻¹ • v
  have hwi : w i = 1 := inv_mul_cancel₀ hi
  have hw : w ≠ 0 := fun h ↦ one_ne_zero (hwi.symm.trans (congrFun h i))
  rw [← polynomialProjectivePoint_smul v hv _ (inv_ne_zero hi) hw,
    polynomialProjectivePoint_eq_normalizedChart w hw hwi, Category.assoc,
    Proj.awayι_toSpecCoeff]
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact (normalizedChartEval w hwi).commutes a

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
private theorem polynomialProjectivePoint_segre_of_normalized
    (v : ι → k) (w : σ → k) (hv : v ≠ 0) (hw : w ≠ 0)
    {i : ι} {j : σ} (hvi : v i = 1) (hwj : w j = 1) (hu : (fun s : ι × σ ↦ v s.1 * w s.2) ≠ 0) :
    pullback.lift (polynomialProjectivePoint v hv) (polynomialProjectivePoint w hw)
      (by simp) ≫ Proj.segre k =
      polynomialProjectivePoint (fun s : ι × σ ↦ v s.1 * w s.2) hu := by
  let f := normalizedChartEval v hvi
  let g := normalizedChartEval w hwj
  let t := Algebra.TensorProduct.lift f g (fun a b ↦ Commute.all _ _)
  let p := TauCeti.AlgebraicGeometry.tensorProductChart
    (IsPullback.of_hasPullback (structureMap[ι]) (structureMap[σ]))
    (iA := Proj.awayι (PGrad[ι]) (X i) (degreeOne i) one_pos)
    (iB := Proj.awayι (PGrad[σ]) (X j) (degreeOne j) one_pos)
    (iC := 𝟙 _) (by rw [Category.comp_id, Proj.awayι_toSpecCoeff])
    (by rw [Category.comp_id, Proj.awayι_toSpecCoeff])
  have hP : pullback.lift (polynomialProjectivePoint v hv) (polynomialProjectivePoint w hw)
      (by simp) = Spec.map (CommRingCat.ofHom t.toRingHom) ≫ p := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, TauCeti.AlgebraicGeometry.tensorProductChart_fst,
        polynomialProjectivePoint_eq_normalizedChart v hv hvi, ← Spec.map_comp_assoc]
      congr 2
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change f a = t (a ⊗ₜ[k] 1)
      simp [t]
    · rw [pullback.lift_snd, Category.assoc, TauCeti.AlgebraicGeometry.tensorProductChart_snd,
        polynomialProjectivePoint_eq_normalizedChart w hw hwj, ← Spec.map_comp_assoc]
      congr 2
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      change g b = t (1 ⊗ₜ[k] b)
      simp [t]
  have huv : (fun s : ι × σ ↦ v s.1 * w s.2) (i, j) = 1 := by simp [hvi, hwj]
  rw [hP, Category.assoc, Proj.tensorProductChart_segre,
    polynomialProjectivePoint_eq_normalizedChart _ hu huv, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  change t.toRingHom.comp (Away.lift (PGrad[(ι × σ)]) (Proj.segreTensorEval k i j).toRingHom _) =
    (normalizedChartEval (fun s : ι × σ ↦ v s.1 * w s.2) huv).toRingHom
  rw [RingHom.comp_homogeneousLocalizationAwayLift]
  have hEval : t.toRingHom.comp (Proj.segreTensorEval k i j).toRingHom =
      eval (fun s : ι × σ ↦ v s.1 * w s.2) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change t ((Proj.segreTensorEval k i j) (C a)) = _
      change t ((Proj.segreTensorEval k i j) (algebraMap k (MvPolynomial (ι × σ) k) a)) =
        eval (fun s : ι × σ ↦ v s.1 * w s.2) (C a)
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, eval_C]
    · rintro ⟨r, s⟩
      change t ((Proj.segreTensorEval k i j) (X (r, s))) = _
      simp [t, f, g, normalizedChartEval_awayXRatio]
  unfold normalizedChartEval
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-level Segre morphism has the usual pairwise product coordinates at every
rational projective point. -/
theorem polynomialProjectivePoint_segre
    (v : ι → k) (w : σ → k) (hv : v ≠ 0) (hw : w ≠ 0)
    (hu : (fun s : ι × σ ↦ v s.1 * w s.2) ≠ 0) :
    pullback.lift (polynomialProjectivePoint v hv) (polynomialProjectivePoint w hw)
      (by simp) ≫ Proj.segre k =
      polynomialProjectivePoint (fun s : ι × σ ↦ v s.1 * w s.2) hu := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  change v i ≠ 0 at hi
  change w j ≠ 0 at hj
  let v₀ := (v i)⁻¹ • v
  let w₀ := (w j)⁻¹ • w
  have hvi : v₀ i = 1 := inv_mul_cancel₀ hi
  have hwj : w₀ j = 1 := inv_mul_cancel₀ hj
  have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (hvi.symm.trans (congrFun h i))
  have hw₀ : w₀ ≠ 0 := fun h ↦ one_ne_zero (hwj.symm.trans (congrFun h j))
  have hu₀ : (fun s : ι × σ ↦ v₀ s.1 * w₀ s.2) ≠ 0 := by
    apply Function.ne_iff.mpr
    exact ⟨(i, j), by simp [hvi, hwj]⟩
  have hScale : (fun s : ι × σ ↦ v₀ s.1 * w₀ s.2) =
      ((v i)⁻¹ * (w j)⁻¹) • (fun s : ι × σ ↦ v s.1 * w s.2) := by
    ext s
    simp only [v₀, w₀, Pi.smul_apply, smul_eq_mul]
    ring
  have h₁ : polynomialProjectivePoint v₀ hv₀ = polynomialProjectivePoint v hv :=
    polynomialProjectivePoint_smul v hv _ (inv_ne_zero hi) hv₀
  have h₂ : polynomialProjectivePoint w₀ hw₀ = polynomialProjectivePoint w hw :=
    polynomialProjectivePoint_smul w hw _ (inv_ne_zero hj) hw₀
  simpa only [h₁, h₂, hScale, polynomialProjectivePoint_smul _ hu _
    (mul_ne_zero (inv_ne_zero hi) (inv_ne_zero hj))] using
    polynomialProjectivePoint_segre_of_normalized v₀ w₀ hv₀ hw₀ hvi hwj hu₀

#print axioms polynomialProjectivePoint_segre

end
end GonalityDensity
