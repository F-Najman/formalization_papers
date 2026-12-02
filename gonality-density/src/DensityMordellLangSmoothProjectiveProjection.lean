import DensityMordellLangSmoothConeProjection
import DensityMordellLangConeProjectiveChart

/-! # The finite bounded linear projection on the normalized projective chart -/

namespace GonalityDensity

open MvPolynomial HomogeneousLocalization

universe u

variable {k σ ι : Type u} [Field k] [CharZero k] [Fintype σ] [Fintype ι]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Linear projection substitution on the actual homogeneous coordinate quotient. -/
noncomputable def gradedPolynomialProjection (I : HomogeneousIdeal (homogeneousSubmodule σ k))
    {n : ℕ} (M : Fin n → σ → k) :
    homogeneousSubmodule (Fin n) k →+*ᵍ I.quotientGrading where
  toRingHom := ((Ideal.Quotient.mkₐ k I.toIdeal).comp (projectionPullback M)).toRingHom
  map_mem := by
    intro d T hT
    exact Submodule.mem_map.mpr ⟨projectionPullback M T,
      projectionPullback_homogeneous M hT, rfl⟩

omit [CharZero k] [Fintype σ] in
private theorem scaled_eval_vanishes
    (I : HomogeneousIdeal (homogeneousSubmodule σ k)) (x : σ → k)
    (hx : ∀ a ∈ I.toIdeal, MvPolynomial.eval x a = 0) (c : k) :
    ∀ a ∈ I.toIdeal, MvPolynomial.eval (c • x) a = 0 := by
  intro a ha
  have he := MvPolynomial.sum_homogeneousComponent a
  rw [← he, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  rw [(homogeneousComponent_isHomogeneous d a).eval_smul,
    hx _ (homogeneousComponent_mem_of_mem I.isHomogeneous ha d), mul_zero]

/-- At a nonzero cone point at least one row of a finite linear projection
has nonzero evaluation. Otherwise all scalar multiples of that point would
make a fixed monic integral equation vanish. -/
theorem exists_nonvanishing_row_of_finite_cone_projection
    (I : HomogeneousIdeal (homogeneousSubmodule σ k)) {n : ℕ}
    (M : Fin n → σ → k) (hfin : (gradedPolynomialProjection I M).toRingHom.Finite)
    (χ : (MvPolynomial σ k ⧸ I.toIdeal) →ₐ[k] k)
    (hχ : ∃ j : σ, χ (Ideal.Quotient.mk I.toIdeal (X j)) ≠ 0) :
    ∃ i : Fin n, χ (gradedPolynomialProjection I M (X i)) ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨j,hj⟩ := hχ
  let g := gradedPolynomialProjection I M
  let x (i : σ) : k := χ (Ideal.Quotient.mk I.toIdeal (X i))
  have hχeval : χ.toRingHom.comp (Ideal.Quotient.mk I.toIdeal) = MvPolynomial.eval x := by
    have h := show χ.comp (Ideal.Quotient.mkₐ k I.toIdeal) = MvPolynomial.aeval x by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X]
      rfl
    exact congrArg AlgHom.toRingHom h
  have hz : ∀ a ∈ I.toIdeal, MvPolynomial.eval x a = 0 := by
    intro a ha
    rw [← hχeval, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  let e (c : k) := Ideal.Quotient.lift I.toIdeal (MvPolynomial.eval (c • x))
    (scaled_eval_vanishes I x hz c)
  have hX (i : Fin n) : g (X i) = Ideal.Quotient.mk I.toIdeal (projectionLinearForm M i) := by
    change Ideal.Quotient.mkₐ k I.toIdeal (MvPolynomial.aeval (projectionLinearForm M) (X i)) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have he (c : k) : (e c).comp g.toRingHom = MvPolynomial.eval (0 : Fin n → k) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g, gradedPolynomialProjection, projectionPullback, e]
    · intro i
      rw [MvPolynomial.eval_X, Pi.zero_apply, RingHom.comp_apply]
      change e c (g (X i)) = 0
      rw [hX]
      change MvPolynomial.eval (c • x) (projectionLinearForm M i) = 0
      have hlin : (projectionLinearForm M i).IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ (fun j _ ↦ (isHomogeneous_X _ j).C_mul _)
      rw [hlin.eval_smul, pow_one]
      have hzero := h i
      change χ (g (X i)) = 0 at hzero
      rw [hX] at hzero
      change (χ.toRingHom.comp (Ideal.Quotient.mk I.toIdeal)) (projectionLinearForm M i) = 0 at hzero
      rw [hχeval] at hzero
      rw [hzero,mul_zero]
  obtain ⟨p,hp,hroot⟩ := hfin.to_isIntegral (Ideal.Quotient.mk I.toIdeal (X j))
  let p₀ := p.map (MvPolynomial.eval (0 : Fin n → k))
  have hp0 : p₀.Monic := hp.map _
  have hall (z : k) : p₀.IsRoot z := by
    let c := z / x j
    have hc : c * x j = z := div_mul_cancel₀ _ hj
    have hroot' := congrArg (e c) hroot
    rw [Polynomial.hom_eval₂, he c, map_zero] at hroot'
    change Polynomial.eval₂ (MvPolynomial.eval (0 : Fin n → k))
      (MvPolynomial.eval (c • x) (X j)) p = 0 at hroot'
    rw [MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, hc] at hroot'
    exact (Polynomial.eval_map _ _).trans hroot'
  have hset : {z : k | p₀.IsRoot z} = Set.univ := Set.eq_univ_of_forall hall
  exact hp0.ne_zero (Polynomial.eq_zero_of_infinite_isRoot p₀ (hset.symm ▸ Set.infinite_univ))

set_option maxHeartbeats 1000000 in
/-- A bounded-degree presentation of a containing cone of dimension `n`
gives a bounded linear projection of the integral component to the projective
space on `n` coordinates. At a nonzero rational point with smooth cone stalk,
a selected normalized chart map is finite and étale on an actual principal
neighborhood of the point. -/
theorem exists_uniform_bounded_projective_projection_etale_chart (bound n : ℕ) :
    ∃ B : ℕ, ∀ (F : ι → MvPolynomial σ k), (∀ i, ∃ d ≤ bound, (F i).IsHomogeneous d) →
      let J := Ideal.span (Set.range F)
      J ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ J) = n →
      ∀ (I : HomogeneousIdeal (homogeneousSubmodule σ k)) [I.toIdeal.IsPrime],
        J ≤ I.toIdeal → ringKrullDim (MvPolynomial σ k ⧸ I.toIdeal) = n →
      ∀ (χ : (MvPolynomial σ k ⧸ I.toIdeal) →ₐ[k] k),
        (∃ j : σ, χ (Ideal.Quotient.mk I.toIdeal (X j)) ≠ 0) →
      let q := RingHom.ker χ.toRingHom
      haveI : q.IsPrime := RingHom.ker_isPrime _
      Algebra.IsSmoothAt k q →
      ∃ (M : Fin n → σ → ℕ), (∀ i j, M i j ≤ B) ∧
        let g := gradedPolynomialProjection I (fun i j ↦ (M i j : k))
        g.toRingHom.Finite ∧ Function.Injective g ∧
        ∃ (i : Fin n) (c : k), c = χ (g (X i)) ∧ c ≠ 0 ∧
          let f : MvPolynomial (Fin n) k := C c⁻¹ * X i
          (Away.map g f).Finite ∧
          ∃ (s : Away I.quotientGrading (g f)),
            (∃ h : IsUnit (χ (g f)), Away.lift I.quotientGrading χ.toRingHom h s ≠ 0) ∧
            ((algebraMap (Away I.quotientGrading (g f)) (Localization.Away s)).comp
              (Away.map g f)).Etale := by
  classical
  obtain ⟨B,hB⟩ :=
    exists_uniform_linear_normalization_etale_at_smooth_rational_point
      (k := k) (σ := σ) (ι := ι) bound n
  refine ⟨B, ?_⟩
  intro F hF J hJ hdJ I _ hJI hdI χ hχ q hSmooth
  let R := MvPolynomial σ k ⧸ I.toIdeal
  have : q.IsMaximal := RingHom.ker_isMaximal_of_surjective χ.toRingHom
    (fun c ↦ ⟨algebraMap k R c, χ.commutes c⟩)
  let A := Localization.AtPrime q
  have : Algebra.FormallySmooth k A := hSmooth
  let φ : A →ₐ[k] k := IsLocalization.liftAlgHom (M := q.primeCompl)
    (f := χ) (fun z ↦ isUnit_iff_ne_zero.mpr z.property)
  obtain ⟨M,hM,hfin,hinj,t,ht,hEt⟩ :=
    hB F hF hJ hdJ I.toIdeal hJI hdI q A φ
  let g := gradedPolynomialProjection I (fun i j ↦ (M i j : k))
  obtain ⟨i,hi⟩ := exists_nonvanishing_row_of_finite_cone_projection I _ hfin χ hχ
  let c := χ (g (X i))
  let f : MvPolynomial (Fin n) k := C c⁻¹ * X i
  have hf : f ∈ homogeneousSubmodule (Fin n) k 1 := (isHomogeneous_X k i).C_mul _
  have hpt : χ (g f) = 1 := by
    change χ (g (C c⁻¹ * X i)) = 1
    rw [map_mul, map_mul]
    have hc : χ (g (C c⁻¹)) = c⁻¹ := by
      change χ (Ideal.Quotient.mkₐ k I.toIdeal (MvPolynomial.aeval (projectionLinearForm
        (fun i j ↦ (M i j : k))) (C c⁻¹))) = c⁻¹
      simp
    rw [hc]
    exact inv_mul_cancel₀ hi
  have ht' : χ t ≠ 0 := ht
  have hEt' : ((algebraMap R (Localization.Away t)).comp g.toRingHom).Etale := by
    let P := MvPolynomial (Fin n) k
    let : Algebra P R := g.toRingHom.toAlgebra
    have he : (algebraMap P (Localization.Away t)).Etale := RingHom.etale_algebraMap.mpr hEt
    exact (IsScalarTower.algebraMap_eq P R (Localization.Away t)) ▸ he
  obtain ⟨hchart,s,hs,hEtS⟩ :=
    projectiveChart_finite_etale_near_normalized_point _ _ g hfin hf χ.toRingHom hpt t ht' hEt'
  exact ⟨M,hM,hfin,hinj,i,c,rfl,hi,hchart,s,⟨hpt.symm ▸ isUnit_one,hs⟩,hEtS⟩

end GonalityDensity

#print axioms GonalityDensity.exists_nonvanishing_row_of_finite_cone_projection

#print axioms GonalityDensity.exists_uniform_bounded_projective_projection_etale_chart
