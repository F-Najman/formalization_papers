import DensityMordellLangConeProjectiveChart
import DensityMordellLangEtaleFormalExpansion
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! # Taylor coordinates on the normalized polynomial projective chart -/

namespace GonalityDensity

open MvPolynomial HomogeneousLocalization

universe u

variable {k : Type u} [Field k] {m : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Setting the selected homogeneous coordinate to its nonzero value leaves
exactly the polynomial algebra on the complementary affine coordinates. -/
noncomputable def normalizedProjectiveSlicePolynomialEquiv
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) :
    (MvPolynomial (Fin (m+1)) k ⧸ Ideal.span {C c⁻¹ * X i - 1}) ≃+*
      MvPolynomial (Fin m) k := by
  let I : Ideal (MvPolynomial (Fin (m+1)) k) := Ideal.span {C c⁻¹ * X i - 1}
  let π := Ideal.Quotient.mkₐ k I
  let y : Fin (m+1) → MvPolynomial (Fin m) k := Fin.insertNth i (C c) X
  let ψ := MvPolynomial.aeval (R := k) y
  have hψ : I ≤ RingHom.ker ψ.toRingHom := Ideal.span_le.mpr (by
    rintro _ rfl
    change ψ (C c⁻¹ * X i - 1) = 0
    simp only [map_sub, map_mul, map_one, ψ, aeval_C, aeval_X, y, Fin.insertNth_apply_same]
    change C c⁻¹ * C c - 1 = (0 : MvPolynomial (Fin m) k)
    rw [← C_mul, inv_mul_cancel₀ hc, map_one, sub_self])
  let p := Ideal.Quotient.lift I ψ.toRingHom (fun a ha ↦ RingHom.mem_ker.mp (hψ ha))
  let q := π.comp (MvPolynomial.rename i.succAbove)
  have hp (x : MvPolynomial (Fin (m+1)) k) : p (π x) = ψ x := rfl
  have hXi : π (X i) = π (C c) := by
    have hz : π (C c⁻¹ * X i - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hmul : π (C c⁻¹) * π (X i) = 1 := by
      simpa only [map_sub,map_mul,map_one,sub_eq_zero] using hz
    calc
      π (X i) = (π (C c) * π (C c⁻¹)) * π (X i) := by
        rw [← map_mul, ← C_mul, mul_inv_cancel₀ hc, map_one, map_one, one_mul]
      _ = _ := by rw [mul_assoc,hmul,mul_one]
  refine RingEquiv.ofRingHom p q.toRingHom ?_ ?_
  · apply MvPolynomial.ringHom_ext
    · intro a
      change p (q (C a)) = C a
      simp only [q, AlgHom.comp_apply, rename_C, hp, ψ, aeval_C]
      rfl
    · intro j
      change p (q (X j)) = X j
      simp [q, hp, ψ, y, Fin.insertNth_apply_succAbove]
  · have hh : (q.toRingHom.comp p).comp π.toRingHom = π.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change q (p (π (C a))) = π (C a)
        rw [hp, aeval_C]
        change q (C a) = π (C a)
        rw [AlgHom.comp_apply, rename_C]
      · intro j
        change q (p (π (X j))) = π (X j)
        refine i.succAboveCases ?_ (fun l ↦ ?_) j
        · rw [hp, aeval_X]
          dsimp only [y]
          rw [Fin.insertNth_apply_same, hXi]
          simp [q]
        · rw [hp, aeval_X]
          dsimp only [y]
          rw [Fin.insertNth_apply_succAbove]
          simp [q]
    apply RingHom.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun hh x

/-- The projective basic-open ring in the normalized degree-one denominator. -/
noncomputable def normalizedProjectiveTargetChartEquiv
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) :
    Away (homogeneousSubmodule (Fin (m+1)) k) (C c⁻¹ * X i) ≃+* MvPolynomial (Fin m) k :=
  (projectiveChartEquiv_coneSlice _ ((isHomogeneous_X k i).C_mul c⁻¹)).trans
    (normalizedProjectiveSlicePolynomialEquiv i c hc)

theorem normalizedProjectiveSlicePolynomialEquiv_apply_mk
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) (p : MvPolynomial (Fin (m+1)) k) :
    normalizedProjectiveSlicePolynomialEquiv i c hc
      (Ideal.Quotient.mk (Ideal.span {C c⁻¹ * X i - 1}) p) =
      MvPolynomial.aeval (R := k) (Fin.insertNth i (C c) (X : Fin m → MvPolynomial (Fin m) k)) p :=
  rfl

/-- Coordinate fractions on the selected normalized target chart. -/
theorem normalizedProjectiveTargetChartEquiv_symm_X
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) (j : Fin m) :
    let G := homogeneousSubmodule (Fin (m+1)) k
    let f := C c⁻¹ * X i
    let hf : f ∈ G 1 := (isHomogeneous_X k i).C_mul c⁻¹
    (normalizedProjectiveTargetChartEquiv i c hc).symm (X j) =
      Away.mk G hf 1 (X (i.succAbove j)) (by change X (i.succAbove j) ∈ G 1; exact isHomogeneous_X k _) := by
  intro G f hf
  apply (normalizedProjectiveTargetChartEquiv i c hc).injective
  rw [RingEquiv.apply_symm_apply]
  change X j = normalizedProjectiveSlicePolynomialEquiv i c hc
    (projectiveChartEquiv_coneSlice G hf (Away.mk G hf 1 (X (i.succAbove j)) _))
  rw [projectiveChartEquiv_coneSlice_apply_mk, normalizedProjectiveSlicePolynomialEquiv_apply_mk,
    aeval_X, Fin.insertNth_apply_succAbove]

theorem normalizedProjectiveTargetChartEquiv_symm_C
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) (a : k) :
    let G := homogeneousSubmodule (Fin (m+1)) k
    let f := C c⁻¹ * X i
    let hf : f ∈ G 1 := (isHomogeneous_X k i).C_mul c⁻¹
    (normalizedProjectiveTargetChartEquiv i c hc).symm (C a) =
      Away.mk G hf 0 (C a) (by change C a ∈ G 0; exact isHomogeneous_C _ _) := by
  intro G f hf
  apply (normalizedProjectiveTargetChartEquiv i c hc).injective
  rw [RingEquiv.apply_symm_apply]
  change C a = normalizedProjectiveSlicePolynomialEquiv i c hc
    (projectiveChartEquiv_coneSlice G hf (Away.mk G hf 0 (C a) _))
  rw [projectiveChartEquiv_coneSlice_apply_mk, normalizedProjectiveSlicePolynomialEquiv_apply_mk,
    aeval_C]
  rfl

/-- The projective degree-one denominator selected by the rational point. -/
noncomputable abbrev normalizedProjectionDenominator (i : Fin (m+1)) (c : k) :
    MvPolynomial (Fin (m+1)) k := C c⁻¹ * X i

variable {R : Type u} [CommRing R] [Algebra k R]
  {H : ℕ → Submodule k R} [GradedAlgebra H]

noncomputable abbrev projectionSourceChart
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H) (i : Fin (m+1)) (c : k) :=
  Away H (g (normalizedProjectionDenominator i c))

noncomputable def projectionChartBranchCoordinateHom
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) (s : projectionSourceChart g i c) :
    MvPolynomial (Fin m) k →+* Localization.Away s :=
  ((algebraMap (projectionSourceChart g i c) (Localization.Away s)).comp
      (Away.map g (normalizedProjectionDenominator i c))).comp
    (normalizedProjectiveTargetChartEquiv i c hc).symm.toRingHom

noncomputable def projectionChartBranchEval
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) (eval : R →+* k)
    (hu : IsUnit (eval (g (normalizedProjectionDenominator i c))))
    (s : projectionSourceChart g i c) (hs : Away.lift H eval hu s ≠ 0) :
    Localization.Away s →+* k :=
  IsLocalization.Away.lift (g := Away.lift H eval hu) s (isUnit_iff_ne_zero.mpr hs)

set_option maxHeartbeats 1000000 in
/-- The selected projective principal chart has its actual algebraic Taylor
expansion in the complementary homogeneous coordinate ratios. -/
theorem exists_projectiveChart_formal_expansion
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) (eval : R →+* k)
    (hconst : ∀ a : k, eval (g (C a)) = a)
    (hu : IsUnit (eval (g (normalizedProjectionDenominator i c))))
    (s : projectionSourceChart g i c) (hs : Away.lift H eval hu s ≠ 0)
    (hEt : ((algebraMap (projectionSourceChart g i c) (Localization.Away s)).comp
      (Away.map g (normalizedProjectionDenominator i c))).Etale) :
    ∃ T : Localization.Away s →+* MvPowerSeries (Fin m) k,
      (∀ x, MvPowerSeries.constantCoeff (T x) = projectionChartBranchEval g i c eval hu s hs x) ∧
      (∀ a : k, T (projectionChartBranchCoordinateHom g i c hc s (C a)) = MvPowerSeries.C a) ∧
      ∀ j : Fin m,
        T (projectionChartBranchCoordinateHom g i c hc s (X j)) =
          MvPowerSeries.C (projectionChartBranchEval g i c eval hu s hs
            (projectionChartBranchCoordinateHom g i c hc s (X j))) + MvPowerSeries.X j := by
  classical
  let G := homogeneousSubmodule (Fin (m+1)) k
  let f := normalizedProjectionDenominator i c
  have hf : f ∈ G 1 := (isHomogeneous_X k i).C_mul c⁻¹
  let S := Localization.Away s
  let P := MvPolynomial (Fin m) k
  let e := normalizedProjectiveTargetChartEquiv i c hc
  let ρ := projectionChartBranchCoordinateHom g i c hc s
  let ψ := projectionChartBranchEval g i c eval hu s hs
  let : Algebra P S := ρ.toAlgebra
  let : Algebra k S := (ρ.comp MvPolynomial.C).toAlgebra
  have : IsScalarTower k P S := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have he : ρ.Etale := RingHom.Etale.stableUnderComposition _ _
    (.of_bijective e.symm.bijective) hEt
  have : Algebra.Etale P S := RingHom.etale_algebraMap.mp he
  have hψ (a : k) : ψ (ρ (C a)) = a := by
    change IsLocalization.Away.lift (g := Away.lift H eval hu) s (isUnit_iff_ne_zero.mpr hs)
      (algebraMap (projectionSourceChart g i c) S
        (Away.map g f (e.symm (C a)))) = a
    rw [IsLocalization.Away.lift_eq, normalizedProjectiveTargetChartEquiv_symm_C]
    let t := Away.mk G hf 0 (C a) (by change C a ∈ G 0; exact isHomogeneous_C _ _)
    change ((Away.lift H eval hu).comp (Away.map g f)) t = a
    rw [Away.lift_comp_map]
    have h := Away.lift_mk (𝒜 := G) (eval.comp g.toRingHom) hu hf 0 (C a)
      (by change C a ∈ G 0; exact isHomogeneous_C _ _)
    simp only [pow_zero, inv_one, Units.val_one, mul_one, RingHom.comp_apply] at h
    exact h.trans (hconst a)
  let φ : S →ₐ[k] k := { ψ with commutes' := hψ }
  obtain ⟨T,hT,hTX⟩ := exists_etaleFormalExpansion (σ := Fin m) φ
  exact ⟨T.toRingHom,hT,T.commutes,hTX⟩

end GonalityDensity

#print axioms GonalityDensity.normalizedProjectiveTargetChartEquiv

#print axioms GonalityDensity.exists_projectiveChart_formal_expansion
