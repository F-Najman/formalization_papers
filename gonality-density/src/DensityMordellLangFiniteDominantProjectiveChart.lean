import DensityMordellLangConeProjectiveChart
import DensityMordellLangProjectiveEtaleJets

/-! # Finite dominant maps on actual degree-one projective charts -/

namespace GonalityDensity

open HomogeneousLocalization MvPolynomial

universe u

/-- Finiteness of a graded cone map descends to an actual degree-one
projective chart, whether or not its locus is étale. -/
theorem projectiveChart_finite_of_graded_finite
    {k P R : Type u} [Field k] [CommRing P] [CommRing R] [Algebra k P] [Algebra k R]
    (G : ℕ → Submodule k P) [GradedAlgebra G] (H : ℕ → Submodule k R) [GradedAlgebra H]
    (g : G →+*ᵍ H) (hg : g.toRingHom.Finite) {f : P} (hf : f ∈ G 1) :
    (Away.map g f).Finite := by
  let J : Ideal P := Ideal.span {f-1}
  let I : Ideal R := Ideal.span {g f-1}
  have hI : J.map g.toRingHom = I := by
    rw [Ideal.map_span, Set.image_singleton, map_sub, map_one]
    rfl
  let τ : (P ⧸ J) →+* (R ⧸ I) :=
    Ideal.quotientMap I g.toRingHom (by rw [← hI]; exact Ideal.le_comap_map)
  let eG := projectiveChartEquiv_coneSlice G hf
  let eH := projectiveChartEquiv_coneSlice H (g.map_mem hf)
  have he : eH.toRingHom.comp (Away.map g f) = τ.comp eG.toRingHom :=
    projectiveChartEquiv_coneSlice_natural G hf H g
  have he' : Away.map g f = eH.symm.toRingHom.comp (τ.comp eG.toRingHom) := by
    apply RingHom.ext
    intro x
    have hh := DFunLike.congr_fun he x
    change eH (Away.map g f x) = τ (eG x) at hh
    change Away.map g f x = eH.symm (τ (eG x))
    rw [← hh, RingEquiv.symm_apply_apply]
  have hτaux (I' : Ideal R) (hI' : J.map g.toRingHom = I') :
      (Ideal.quotientMap (I := J) I' g.toRingHom (by rw [← hI']; exact Ideal.le_comap_map)).Finite := by
    subst I'
    exact RingHom.finite_isStableUnderBaseChange.quotientMap g.toRingHom J hg
  rw [he']
  exact (RingHom.Finite.of_surjective _ eH.symm.surjective).comp
    ((hτaux I hI).comp (RingHom.Finite.of_surjective _ eG.surjective))

/-- Dominance of a graded cone map descends to the actual projective chart. -/
theorem projectiveChart_injective_of_graded_injective
    {k P R : Type u} [Field k] [CommRing P] [CommRing R] [Algebra k P] [Algebra k R]
    (G : ℕ → Submodule k P) [GradedAlgebra G] (H : ℕ → Submodule k R) [GradedAlgebra H]
    (g : G →+*ᵍ H) (hg : Function.Injective g) (f : P) :
    Function.Injective (Away.map g f) := by
  let sf := Submonoid.powers f
  let sg := Submonoid.powers (g f)
  have hc : sf ≤ sg.comap g.toRingHom := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp⟩
  let hmap : Localization sf →+* Localization sg := IsLocalization.map _ _ hc
  have hloc : Function.Injective hmap := by
    refine IsLocalization.injective_of_map_algebraMap_zero (M := sf) (Localization sf) hmap ?_
    intro x hx
    have hz : algebraMap R (Localization sg) (g.toRingHom x) = 0 := by
      simpa only [hmap, IsLocalization.map_eq] using hx
    obtain ⟨v,hv⟩ := (IsLocalization.map_eq_zero_iff sg _ _).mp hz
    obtain ⟨n,hn⟩ := v.property
    change (g f)^n = (v : R) at hn
    have hh : f ^ n * x = 0 := hg (by
      rw [map_mul, map_pow, map_zero, hn]
      exact hv)
    exact (IsLocalization.map_eq_zero_iff sf _ _).mpr
      ⟨⟨f ^ n, ⟨n,rfl⟩⟩, hh⟩
  intro x y h
  apply HomogeneousLocalization.val_injective
  apply hloc
  have hh := congrArg HomogeneousLocalization.val h
  simpa only [Away.map, HomogeneousLocalization.val_map, hmap] using hh

section ActualChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  {m : ℕ} {H : ℕ → Submodule k R} [GradedAlgebra H]

/-- The actual map from complementary polynomial coordinates to the selected
degree-zero coordinate ring, before shrinking by a derivative. -/
noncomputable def projectionChartCoordinateHom
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) :
    MvPolynomial (Fin m) k →+* projectionSourceChart g i c :=
  (Away.map g (normalizedProjectionDenominator i c)).comp
    (normalizedProjectiveTargetChartEquiv i c hc).symm.toRingHom

/-- Finiteness and dominance of the selected cone projection give those
properties for the actual affine polynomial projection chart. -/
theorem projectionChartCoordinateHom_finite_injective
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (hg : g.toRingHom.Finite) (hi : Function.Injective g)
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) :
    (projectionChartCoordinateHom g i c hc).Finite ∧
      Function.Injective (projectionChartCoordinateHom g i c hc) := by
  let G := homogeneousSubmodule (Fin (m+1)) k
  let f := normalizedProjectionDenominator i c
  have hf : f ∈ G 1 := (isHomogeneous_X k i).C_mul c⁻¹
  let e := normalizedProjectiveTargetChartEquiv i c hc
  exact ⟨(projectiveChart_finite_of_graded_finite G H g hg hf).comp
      (RingHom.Finite.of_surjective _ e.symm.surjective),
    (projectiveChart_injective_of_graded_injective G H g hi f).comp e.symm.injective⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the selected point the polynomial projection coordinates are exactly
the ratios of complementary coordinates by the selected denominator. -/
theorem projectionChartCoordinateHom_eval_X
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) (eval : R →+* k)
    (hu : IsUnit (eval (g (normalizedProjectionDenominator i c))))
    (j : Fin m) :
    Away.lift H eval hu (projectionChartCoordinateHom g i c hc (X j)) =
      eval (g (X (i.succAbove j))) / eval (g (normalizedProjectionDenominator i c)) := by
  let G := homogeneousSubmodule (Fin (m+1)) k
  let f := normalizedProjectionDenominator i c
  let hf : f ∈ G 1 := (isHomogeneous_X k i).C_mul c⁻¹
  change Away.lift H eval hu (Away.map g f
    ((normalizedProjectiveTargetChartEquiv i c hc).symm (X j))) = _
  rw [normalizedProjectiveTargetChartEquiv_symm_X]
  change ((Away.lift H eval hu).comp (Away.map g f))
    (Away.mk G hf 1 (X (i.succAbove j)) _) = _
  rw [Away.lift_comp_map, Away.lift_mk, pow_one]
  simp only [div_eq_mul_inv, Units.val_inv_eq_inv_val, hu.unit_spec, RingHom.comp_apply]
  rfl

/-- The actual rational point of the selected chart, with the ground field
structure induced by its polynomial projection coordinates. -/
noncomputable def projectionChartPointAlgHom
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) (eval : R →+* k)
    (hconst : ∀ a : k, eval (g (C a)) = a)
    (hu : IsUnit (eval (g (normalizedProjectionDenominator i c)))) :
    let A := projectionSourceChart g i c
    let ρ := projectionChartCoordinateHom g i c hc
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    A →ₐ[k] k := by
  intro A ρ
  letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  refine ⟨Away.lift H eval hu,fun a => ?_⟩
  change Away.lift H eval hu (ρ (C a)) = a
  change Away.lift H eval hu (Away.map g (normalizedProjectionDenominator i c)
    ((normalizedProjectiveTargetChartEquiv i c hc).symm (C a))) = a
  rw [normalizedProjectiveTargetChartEquiv_symm_C]
  let G := homogeneousSubmodule (Fin (m+1)) k
  let f := normalizedProjectionDenominator i c
  let hf : f ∈ G 1 := (isHomogeneous_X k i).C_mul c⁻¹
  change ((Away.lift H eval hu).comp (Away.map g f))
    (Away.mk G hf 0 (C a) _) = a
  rw [Away.lift_comp_map, Away.lift_mk]
  simpa using hconst a

/-- The selected projective chart is integral whenever the selected cone is
integral and the denominator is nonzero. -/
theorem isDomain_projectionSourceChart [IsDomain R]
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) (hf : g (normalizedProjectionDenominator i c) ≠ 0) :
    IsDomain (projectionSourceChart g i c) := by
  let f := g (normalizedProjectionDenominator i c)
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers f) (Localization.Away f)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))
  exact Function.Injective.isDomain (algebraMap (projectionSourceChart g i c) (Localization.Away f))
    (HomogeneousLocalization.val_injective _)

/-- Reading a homogeneous cone element in the selected normalized chart. -/
noncomputable abbrev projectionChartReadCone
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) : R →+* projectionSourceChart g i c :=
  coneToProjectiveChart H (g.map_mem
    (show normalizedProjectionDenominator i c ∈ homogeneousSubmodule (Fin (m+1)) k 1 from
      (isHomogeneous_X k i).C_mul c⁻¹))

theorem projectionChartReadCone_surjective
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H) (i : Fin (m+1)) (c : k) :
    Function.Surjective (projectionChartReadCone g i c) := by
  intro z
  let f := g (normalizedProjectionDenominator i c)
  let hf : f ∈ H 1 := g.map_mem ((isHomogeneous_X k i).C_mul c⁻¹)
  obtain ⟨d,a,ha,rfl⟩ := Away.mk_surjective H hf z
  exact ⟨a, coneToProjectiveChart_apply_homogeneous H hf a (by simpa using ha)⟩

theorem projectionChartReadCone_denominator
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H) (i : Fin (m+1)) (c : k) :
    projectionChartReadCone g i c (g (normalizedProjectionDenominator i c)) = 1 := by
  let f := g (normalizedProjectionDenominator i c)
  let hf : f ∈ H 1 := g.map_mem ((isHomogeneous_X k i).C_mul c⁻¹)
  change coneToProjectiveChart H hf f = 1
  rw [coneToProjectiveChart_apply_homogeneous H hf f hf, Away.mk_self]

set_option backward.isDefEq.respectTransparency false in
theorem projectionChartCoordinateHom_X_eq_readCone
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) (j : Fin m) :
    projectionChartCoordinateHom g i c hc (X j) =
      projectionChartReadCone g i c (g (X (i.succAbove j))) := by
  change Away.map g (normalizedProjectionDenominator i c)
    ((normalizedProjectiveTargetChartEquiv i c hc).symm (X j)) = _
  rw [normalizedProjectiveTargetChartEquiv_symm_X, Away.map_mk]
  exact (coneToProjectiveChart_apply_homogeneous H _ _
    (g.map_mem (isHomogeneous_X k (i.succAbove j)))).symm

set_option backward.isDefEq.respectTransparency false in
theorem projectionChartCoordinateHom_C_eq_readCone
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) (hc : c ≠ 0) (a : k) :
    projectionChartCoordinateHom g i c hc (C a) =
      projectionChartReadCone g i c (g (C a)) := by
  change Away.map g (normalizedProjectionDenominator i c)
    ((normalizedProjectiveTargetChartEquiv i c hc).symm (C a)) = _
  rw [normalizedProjectiveTargetChartEquiv_symm_C, Away.map_mk]
  exact (coneToProjectiveChart_apply_homogeneous H _ _
    (g.map_mem (isHomogeneous_C _ _))).symm

theorem projectionChartReadCone_eval_degree_one
    (g : homogeneousSubmodule (Fin (m+1)) k →+*ᵍ H)
    (i : Fin (m+1)) (c : k) (eval : R →+* k)
    (hu : IsUnit (eval (g (normalizedProjectionDenominator i c))))
    (a : R) (ha : a ∈ H 1) :
    Away.lift H eval hu (projectionChartReadCone g i c a) =
      eval a / eval (g (normalizedProjectionDenominator i c)) := by
  rw [projectionChartReadCone, coneToProjectiveChart_apply_homogeneous H _ a ha,
    Away.lift_mk, pow_one, div_eq_mul_inv, Units.val_inv_eq_inv_val, hu.unit_spec]

end ActualChart

#print axioms projectiveChart_finite_of_graded_finite
#print axioms projectiveChart_injective_of_graded_injective
#print axioms projectionChartCoordinateHom_finite_injective
#print axioms projectionChartCoordinateHom_eval_X
#print axioms projectionChartPointAlgHom

end GonalityDensity
