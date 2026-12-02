import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Finite
import TauCeti.RingTheory.RingHom.Quotient
import TauCeti.RingTheory.Localization.Away.Quotient

/-! # A degree-one projective chart as a slice of the affine cone -/

namespace GonalityDensity

open DirectSum HomogeneousLocalization
universe u

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
  (G : ℕ → Submodule k A) [GradedAlgebra G] {f : A} (hf : f ∈ G 1)

private noncomputable def chartNumeratorMap (n : ℕ) : G n →+ Away G f :=
  (Away.mkLinearMap (R := k) (𝒜 := G) hf n).toAddMonoidHom.comp
    (LinearEquiv.ofEq _ _ (by simp : G n = G (n • 1))).toLinearMap.toAddMonoidHom

private theorem chartNumeratorMap_apply (n : ℕ) (a : G n) :
    chartNumeratorMap G hf n a = Away.mk G hf n a (by simp [a.property]) := by
  simp [chartNumeratorMap]

/-- Divide every homogeneous component of degree n by fⁿ and add the resulting
degree-zero fractions. -/
noncomputable def coneToProjectiveChart : A →+* Away G f := by
  classical
  refine (DirectSum.toSemiring (chartNumeratorMap G hf) ?_ ?_).comp
    (DirectSum.decomposeRingEquiv G).toRingHom
  · rw [chartNumeratorMap_apply]
    apply HomogeneousLocalization.val_injective
    simp [Away.val_mk]
  · intro i j a b
    rw [chartNumeratorMap_apply, chartNumeratorMap_apply, chartNumeratorMap_apply]
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, val_mul, Localization.mk_mul]
    congr 1
    ext
    simp [pow_add]

theorem coneToProjectiveChart_apply_homogeneous {n : ℕ} (a : A) (ha : a ∈ G n) :
    coneToProjectiveChart G hf a = Away.mk G hf n a (by simpa using ha) := by
  classical
  unfold coneToProjectiveChart
  simp only [RingHom.comp_apply]
  change DirectSum.toSemiring _ _ _ (DirectSum.decompose G a) = _
  rw [DirectSum.decompose_of_mem G ha, DirectSum.toSemiring_of, chartNumeratorMap_apply]

/-- The projective basic open D₊(f) is the affine slice of the cone at f=1
for any homogeneous f of degree one. -/
noncomputable def projectiveChartEquiv_coneSlice :
    Away G f ≃+* (A ⧸ Ideal.span {f-1}) := by
  classical
  let I : Ideal A := Ideal.span {f-1}
  let π := Ideal.Quotient.mk I
  have hπ : π f = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (f-1)) :
      f - 1 ∈ I)
    rw [map_sub, map_one, sub_eq_zero] at h
    exact h
  let p := Away.lift G π (hπ.symm ▸ isUnit_one)
  have hp (n : ℕ) (a : A) (ha : a ∈ G (n • 1)) :
      p (Away.mk G hf n a ha) = π a := by
    have hu : (hπ.symm ▸ isUnit_one : IsUnit (π f)).unit = 1 := Units.ext hπ
    simp [p, Away.lift_mk, hu]
  let q := coneToProjectiveChart G hf
  have hq : q f = 1 := by
    rw [coneToProjectiveChart_apply_homogeneous G hf f hf, Away.mk_self]
  let r := Ideal.Quotient.lift I q (fun a ha ↦ by
    have hI : I ≤ RingHom.ker q := Ideal.span_le.mpr (by
      rintro z rfl
      change q (f - 1) = 0
      rw [map_sub, hq, map_one, sub_self])
    exact RingHom.mem_ker.mp (hI ha))
  refine RingEquiv.ofRingHom p r ?_ ?_
  · apply RingHom.ext
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    change p (q a) = π a
    rw [← DirectSum.sum_support_decompose G a, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [coneToProjectiveChart_apply_homogeneous G hf _
      (DirectSum.decompose G a n).property, hp]
  · apply RingHom.ext
    intro z
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective G hf z
    change r (p (Away.mk G hf n a ha)) = _
    rw [hp]
    change q a = _
    have ha' : a ∈ G n := by simpa using ha
    rw [coneToProjectiveChart_apply_homogeneous G hf a ha']
    rfl

@[simp]
theorem projectiveChartEquiv_coneSlice_apply_mk (n : ℕ) (a : A) (ha : a ∈ G (n • 1)) :
    projectiveChartEquiv_coneSlice G hf (Away.mk G hf n a ha) =
      Ideal.Quotient.mk (Ideal.span {f-1}) a := by
  have hπ : Ideal.Quotient.mk (Ideal.span {f - 1}) f = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (f-1)) :
      f - 1 ∈ Ideal.span {f-1})
    rwa [map_sub, map_one, sub_eq_zero] at h
  change Away.lift G (Ideal.Quotient.mk (Ideal.span {f - 1}))
    (hπ.symm ▸ isUnit_one) (Away.mk G hf n a ha) = _
  have hu : (hπ.symm ▸ isUnit_one :
      IsUnit (Ideal.Quotient.mk (Ideal.span {f - 1}) f)).unit = 1 := Units.ext hπ
  simp [hu]

/-- Pullback of a projective chart agrees under the cone-slice equivalence
with base change of the cone map along the hyperplane f=1. -/
theorem projectiveChartEquiv_coneSlice_natural
    {C : Type*} [CommRing C] [Algebra k C] (H : ℕ → Submodule k C) [GradedAlgebra H]
    (g : G →+*ᵍ H) :
    let τ := Ideal.quotientMap (Ideal.span {g f - 1}) g.toRingHom
      (show Ideal.span {f - 1} ≤ Ideal.comap g.toRingHom (Ideal.span {g f - 1}) from by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_sub, map_one]
        exact le_rfl)
    (projectiveChartEquiv_coneSlice H (g.map_mem hf)).toRingHom.comp (Away.map g f) =
      τ.comp (projectiveChartEquiv_coneSlice G hf).toRingHom := by
  intro τ
  apply RingHom.ext
  intro z
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective G hf z
  change projectiveChartEquiv_coneSlice H (g.map_mem hf)
      (Away.map g f (Away.mk G hf n a ha)) =
    τ (projectiveChartEquiv_coneSlice G hf (Away.mk G hf n a ha))
  rw [Away.map_mk, projectiveChartEquiv_coneSlice_apply_mk,
    projectiveChartEquiv_coneSlice_apply_mk]
  rfl

/-- An étale principal neighborhood in the cone remains étale after
restricting the base by any ideal, with the localized element simply reduced. -/
theorem ringHom_etale_away_quotient_baseChange
    {P R : Type u} [CommRing P] [CommRing R] (g : P →+* R)
    (J : Ideal P) (t : R) (h : ((algebraMap R (Localization.Away t)).comp g).Etale) :
    let I := J.map g
    let ψ := Ideal.quotientMap I g Ideal.le_comap_map
    ((algebraMap (R ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))).comp ψ).Etale := by
  intro I ψ
  let T := Localization.Away t
  let γ := (algebraMap R T).comp g
  let K := I.map (algebraMap R T)
  let Z := T ⧸ K
  have he : J.map γ = K := by
    exact (Ideal.map_map g (algebraMap R T)).symm
  let ρ := Ideal.quotientMap (J.map γ) γ Ideal.le_comap_map
  let φ : (P ⧸ J) →+* Z := (Ideal.quotEquivOfEq he).toRingHom.comp ρ
  have hφ : φ.Etale :=
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.isStableUnderBaseChange.quotientMap _ _ h)
      (RingHom.Etale.of_bijective (Ideal.quotEquivOfEq he).bijective)
  let e := IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I t)) Z
    (Localization.Away (Ideal.Quotient.mk I t))
  have hg : e.toRingHom.comp φ =
      (algebraMap (R ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))).comp ψ := by
    apply RingHom.ext
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    change e (Ideal.Quotient.mk K (γ p)) =
      algebraMap (R ⧸ I) (Localization.Away (Ideal.Quotient.mk I t)) (Ideal.Quotient.mk I (g p))
    exact e.commutes (Ideal.Quotient.mk I (g p))
  rw [← hg]
  exact RingHom.Etale.stableUnderComposition _ _ hφ (.of_bijective e.bijective)

set_option maxHeartbeats 1800000 in
/-- The projective basic-open map is finite if its homogeneous cone map is
finite. An étale principal neighborhood in the cone gives an actual étale
principal neighborhood on the projective chart after fixing the denominator
to one. -/
theorem projectiveChart_finite_etale_near_normalized_point
    {K P R : Type u} [Field K] [CommRing P] [CommRing R] [Algebra K P] [Algebra K R]
    (G : ℕ → Submodule K P) [GradedAlgebra G] (H : ℕ → Submodule K R) [GradedAlgebra H]
    (g : G →+*ᵍ H) (hg : g.toRingHom.Finite) {f : P} (hf : f ∈ G 1)
    (eval : R →+* K) (hpoint : eval (g f) = 1)
    (t : R) (ht : eval t ≠ 0)
    (hétale : ((algebraMap R (Localization.Away t)).comp g.toRingHom).Etale) :
    (Away.map g f).Finite ∧
      ∃ s : Away H (g f), (Away.lift H eval (hpoint.symm ▸ isUnit_one)) s ≠ 0 ∧
        ((algebraMap (Away H (g f)) (Localization.Away s)).comp (Away.map g f)).Etale := by
  let J : Ideal P := Ideal.span {f-1}
  let I : Ideal R := Ideal.span {g f-1}
  have hI : J.map g.toRingHom = I := by
    rw [Ideal.map_span, Set.image_singleton, map_sub, map_one]
    rfl
  let π := Ideal.Quotient.mk I
  let τ : (P ⧸ J) →+* (R ⧸ I) :=
    Ideal.quotientMap I g.toRingHom (by rw [← hI]; exact Ideal.le_comap_map)
  let eG := projectiveChartEquiv_coneSlice G hf
  let eH := projectiveChartEquiv_coneSlice H (g.map_mem hf)
  have he : eH.toRingHom.comp (Away.map g f) = τ.comp eG.toRingHom :=
    projectiveChartEquiv_coneSlice_natural G hf H g
  have he' : Away.map g f = eH.symm.toRingHom.comp (τ.comp eG.toRingHom) := by
    apply RingHom.ext
    intro x
    have hh := congrArg (fun z : Away G f →+* (R ⧸ I) ↦ z x) he
    change eH (Away.map g f x) = τ (eG x) at hh
    change Away.map g f x = eH.symm (τ (eG x))
    rw [← hh, RingEquiv.symm_apply_apply]
  have hτaux (I' : Ideal R) (hI' : J.map g.toRingHom = I') :
      (Ideal.quotientMap (I := J) I' g.toRingHom (by rw [← hI']; exact Ideal.le_comap_map)).Finite := by
    subst I'
    exact RingHom.finite_isStableUnderBaseChange.quotientMap g.toRingHom J hg
  have hτ : τ.Finite := by simpa only [τ] using hτaux I hI
  refine ⟨?_, ?_⟩
  · rw [he']
    exact (RingHom.Finite.of_surjective _ eH.symm.surjective).comp
      (hτ.comp (RingHom.Finite.of_surjective _ eG.surjective))
  let s := eH.symm (π t)
  have hs : eH s = π t := eH.apply_symm_apply _
  have hx : ∀ a ∈ I, eval a = 0 := by
    have hl : I ≤ RingHom.ker eval := Ideal.span_le.mpr (by
      rintro _ rfl
      change eval (g f - 1) = 0
      rw [map_sub,hpoint,map_one,sub_self])
    exact fun a ha ↦ RingHom.mem_ker.mp (hl ha)
  let ε := Ideal.Quotient.lift I eval hx
  have hε (x : Away H (g f)) :
      Away.lift H eval (hpoint.symm ▸ isUnit_one) x = ε (eH x) := by
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective H (g.map_mem hf) x
    change Away.lift H eval (hpoint.symm ▸ isUnit_one)
      (Away.mk H (g.map_mem hf) n a ha) = ε (projectiveChartEquiv_coneSlice H
        (g.map_mem hf) (Away.mk H (g.map_mem hf) n a ha))
    rw [projectiveChartEquiv_coneSlice_apply_mk, Away.lift_mk]
    have hu : (hpoint.symm ▸ isUnit_one : IsUnit (eval (g f))).unit = 1 := Units.ext hpoint
    simp [hu, ε]
    rfl
  refine ⟨s, ?_, ?_⟩
  · rw [hε,hs]
    exact ht
  have hτtAux (I' : Ideal R) (hI' : J.map g.toRingHom = I') :
      ((algebraMap (R ⧸ I') (Localization.Away (Ideal.Quotient.mk I' t))).comp
        (Ideal.quotientMap (I := J) I' g.toRingHom (by rw [← hI']; exact Ideal.le_comap_map))).Etale := by
    subst I'
    exact ringHom_etale_away_quotient_baseChange g.toRingHom J t hétale
  have hτt : ((algebraMap (R ⧸ I) (Localization.Away (π t))).comp τ).Etale := by
    simpa only [π, τ] using hτtAux I hI
  have hm : (Submonoid.powers (π t)).map eH.symm.toMonoidHom =
      Submonoid.powers s := by
    rw [Submonoid.map_powers]
    rfl
  let eLocal := IsLocalization.ringEquivOfRingEquiv (Localization.Away (π t))
    (Localization.Away s) eH.symm hm
  have hcomp : (algebraMap (Away H (g f)) (Localization.Away s)).comp (Away.map g f) =
      eLocal.toRingHom.comp (((algebraMap (R ⧸ I) (Localization.Away (π t))).comp τ).comp eG.toRingHom) := by
    apply RingHom.ext
    intro x
    have hh := congrArg (fun z : Away G f →+* (R ⧸ I) ↦ z x) he
    change eH (Away.map g f x) = τ (eG x) at hh
    change algebraMap (Away H (g f)) (Localization.Away s) (Away.map g f x) =
      eLocal (algebraMap (R ⧸ I) (Localization.Away (π t)) (τ (eG x)))
    calc
      _ = algebraMap (Away H (g f)) (Localization.Away s) (eH.symm (τ (eG x))) := by
        rw [← hh, RingEquiv.symm_apply_apply]
      _ = _ := (IsLocalization.ringEquivOfRingEquiv_eq (S := Localization.Away (π t))
        (Q := Localization.Away s) hm (τ (eG x))).symm
  have hh := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _ (.of_bijective eG.bijective) hτt)
    (.of_bijective eLocal.bijective)
  exact hcomp.symm ▸ hh

end GonalityDensity

#print axioms GonalityDensity.projectiveChartEquiv_coneSlice

#print axioms GonalityDensity.projectiveChartEquiv_coneSlice_natural

#print axioms GonalityDensity.ringHom_etale_away_quotient_baseChange

#print axioms GonalityDensity.projectiveChart_finite_etale_near_normalized_point
