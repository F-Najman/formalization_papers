import IgusaFourSpecializationChart
import IgusaFourDeuring

/-! # The points of the smooth affine conic chart -/

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial

namespace IgusaLevelFour

noncomputable section

variable (K : Type) [Field K] [NeZero (2 : K)]

private theorem smoothConicParameter_iff (t : K) :
    (1 + t ^ 2 ≠ 0 ∧ conicLegendreValue t ≠ 0 ∧ conicLegendreValue t ≠ 1) ↔
      t * (t ^ 4 - 1) ≠ 0 := by
  by_cases hd : 1 + t ^ 2 = 0
  · have hh : t ^ 4 - 1 = 0 := by
      linear_combination (t ^ 2 - 1) * hd
    simp [hd, hh]
  have h₀ : conicLegendreValue t ≠ 0 ↔ t ≠ 0 := by
    change (2 * t / (1 + t ^ 2)) ^ 2 ≠ 0 ↔ t ≠ 0
    simp [NeZero.ne (2 : K), hd]
  have complement : 1 - conicLegendreValue t = ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 := by
    change 1 - (2 * t / (1 + t ^ 2)) ^ 2 = ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2
    field_simp [hd]
    ring
  have h₁ : conicLegendreValue t ≠ 1 ↔ t ^ 2 - 1 ≠ 0 := by
    rw [ne_comm, ← sub_ne_zero, complement, pow_ne_zero_iff (by decide), div_ne_zero_iff,
      and_iff_left hd, sub_ne_zero, sub_ne_zero, ne_comm]
  rw [h₀, h₁]
  rw [show t * (t ^ 4 - 1) = t * (t ^ 2 - 1) * (1 + t ^ 2) by ring]
  simpa only [mul_ne_zero_iff] using (and_comm (a := 1 + t ^ 2 ≠ 0) (b := t ≠ 0 ∧ t ^ 2 - 1 ≠ 0))

private abbrev chartVariable : ConicOpenRing K := algebraMap K[X] (ConicOpenRing K) X

private theorem conicOpenEvaluation_unit (t : SmoothConicParameter K) :
    IsUnit ((Polynomial.evalRingHom t.val) (conicOpenPolynomial K)) := by
  refine isUnit_iff_ne_zero.mpr ?_
  simpa [conicOpenPolynomial] using (smoothConicParameter_iff K t.val).mp t.property

/-- Evaluation at a smooth parameter defines a point of the localized conic chart. -/
def conicOpenEvaluation (t : SmoothConicParameter K) : ConicOpenRing K →ₐ[K] K where
  toRingHom := IsLocalization.Away.lift (conicOpenPolynomial K)
    (g := Polynomial.evalRingHom t.val) (conicOpenEvaluation_unit K t)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply K K[X] (ConicOpenRing K)]
    change IsLocalization.Away.lift (conicOpenPolynomial K)
      (g := Polynomial.evalRingHom t.val) (conicOpenEvaluation_unit K t) (algebraMap K[X] (ConicOpenRing K) (C a)) = a
    rw [IsLocalization.Away.lift_eq]
    exact eval_C

theorem conicOpenEvaluation_algebraMap (t : SmoothConicParameter K) (f : K[X]) :
    conicOpenEvaluation K t (algebraMap K[X] (ConicOpenRing K) f) = f.eval t.val :=
  IsLocalization.Away.lift_eq _ (conicOpenEvaluation_unit K t) _

/-- K-algebra-valued points on the chart correspond to its smooth parameters. -/
def smoothConicParameterEquiv : SmoothConicParameter K ≃ (ConicOpenRing K →ₐ[K] K) := by
  let value (f : ConicOpenRing K →ₐ[K] K) := f (chartVariable K)
  have heval (f : ConicOpenRing K →ₐ[K] K) (P : K[X]) :
      f (algebraMap K[X] (ConicOpenRing K) P) = P.eval (value f) := by
    let a : K[X] →ₐ[K] K := f.comp (IsScalarTower.toAlgHom K K[X] (ConicOpenRing K))
    have ha : a = aeval (value f) := Polynomial.algHom_ext (by rw [aeval_X]; rfl)
    exact (congrArg (fun g : K[X] →ₐ[K] K ↦ g P) ha).trans (Polynomial.aeval_def .. |>.trans
      (Polynomial.eval₂_at_apply _ _))
  let smooth (f : ConicOpenRing K →ₐ[K] K) : SmoothConicParameter K :=
    ⟨value f, (smoothConicParameter_iff K _).mpr (by
      have h := (IsLocalization.Away.algebraMap_isUnit (S := ConicOpenRing K)
        (conicOpenPolynomial K)).map f.toRingHom
      change IsUnit (f (algebraMap K[X] (ConicOpenRing K) (conicOpenPolynomial K))) at h
      rw [heval f, isUnit_iff_ne_zero] at h
      simpa [conicOpenPolynomial] using h)⟩
  refine ⟨conicOpenEvaluation K, smooth, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    exact (conicOpenEvaluation_algebraMap K t X).trans eval_X
  · intro f
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (.powers (conicOpenPolynomial K))
    apply RingHom.ext
    intro P
    exact (conicOpenEvaluation_algebraMap K (smooth f) P).trans (heval f P).symm

/-- The parameter of the specialized Legendre equation is the rational conic formula. -/
theorem conicOpenEvaluation_parameter (t : SmoothConicParameter K) :
    conicOpenEvaluation K t (conicOpenParameter K) = conicLegendreValue t.val := by
  have he := conicOpenParameter_map K (conicOpenEvaluation K t).toRingHom
  change conicOpenEvaluation K t (conicOpenParameter K) =
    (2 * conicOpenEvaluation K t (chartVariable K) /
      (1 + conicOpenEvaluation K t (chartVariable K) ^ 2)) ^ 2 at he
  rw [conicOpenEvaluation_algebraMap, eval_X] at he
  exact he

/-- The ground-field point of the affine chart corresponding to a parameter. -/
def conicOpenPoint (t : SmoothConicParameter K) : Spec (.of K) ⟶ Spec (.of (ConicOpenRing K)) :=
  Spec.map (CommRingCat.ofHom (conicOpenEvaluation K t).toRingHom)

/-- The structural map of the conic chart over K. -/
abbrev conicChartStructureMap : Spec (.of (ConicOpenRing K)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (ConicOpenRing K)))

theorem conicOpenPoint_over (t : SmoothConicParameter K) :
    conicOpenPoint K t ≫ conicChartStructureMap K = 𝟙 _ := by
  rw [conicOpenPoint, conicChartStructureMap, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (conicOpenEvaluation K t).commutes))

/-- The parametrizations give all K-valued points of the chart over its ground field. -/
theorem exists_conicOpenPoint (g : Spec (.of K) ⟶ Spec (.of (ConicOpenRing K)))
    (hg : g ≫ conicChartStructureMap K = 𝟙 _) :
    ∃ t : SmoothConicParameter K, conicOpenPoint K t = g := by
  obtain ⟨a, ha⟩ := Spec.homEquiv.symm.surjective g
  rw [Spec.homEquiv_symm_apply] at ha
  have hconst : CommRingCat.ofHom (algebraMap K (ConicOpenRing K)) ≫ a = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ha, Spec.map_id]
    exact hg
  let f : ConicOpenRing K →ₐ[K] K :=
    ⟨a.hom, fun c ↦ congrArg (fun m : CommRingCat.of K ⟶ CommRingCat.of K ↦ m c) hconst⟩
  obtain ⟨t, ht⟩ := (smoothConicParameterEquiv K).surjective f
  refine ⟨t, ?_⟩
  change conicOpenEvaluation K t = f at ht
  unfold conicOpenPoint
  rw [ht]
  exact ha

theorem conicOpenPoint_injective : Function.Injective (conicOpenPoint K) := by
  intro t u he
  apply (smoothConicParameterEquiv K).injective
  apply AlgHom.toRingHom_injective
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)

#print axioms smoothConicParameterEquiv
#print axioms exists_conicOpenPoint

end

end IgusaLevelFour
