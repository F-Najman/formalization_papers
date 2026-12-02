import TauCeti.Algebra.Module.GradedModule.HilbertSerre
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.Ideal.HilbertSamuel

/-! # Hilbert–Samuel polynomiality for ideals of finite colength -/

open scoped DirectSum
open DirectSum Filter MvPolynomial

namespace GonalityDensity

private def extendNatGrading {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ℕ → Submodule R M) (z : ℤ) : Submodule R M :=
  if 0 ≤ z then ℳ z.toNat else ⊥

private theorem extendNatGrading_natCast {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ℕ → Submodule R M) (n : ℕ) : extendNatGrading ℳ n = ℳ n := by
  simp [extendNatGrading]

private theorem isInternal_extendNatGrading {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) (h : DirectSum.IsInternal ℳ) :
    DirectSum.IsInternal (extendNatGrading ℳ) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro z
    by_cases hz : 0 ≤ z
    · rw [extendNatGrading, ite_eq_left hz]
      apply (h.submodule_iSupIndep z.toNat).mono_right
      refine iSup_le fun w ↦ iSup_le fun hwz ↦ ?_
      by_cases hw : 0 ≤ w
      · rw [extendNatGrading, ite_eq_left hw]
        have hne : w.toNat ≠ z.toNat := by omega
        exact le_iSup_of_le w.toNat (le_iSup_of_le hne le_rfl)
      · simp [extendNatGrading, hw]
    · simp [extendNatGrading, hz]
  · apply top_unique
    rw [← h.submodule_iSup_eq_top]
    apply iSup_le
    intro n
    rw [← extendNatGrading_natCast ℳ n]
    exact le_iSup (extendNatGrading ℳ) (n : ℤ)

/-- The associated-graded length series has a polynomial numerator after
multiplication by one factor of (1-X) for each ideal generator. -/
theorem exists_adicGradedLengthSeries_numerator {R σ : Type*} [CommRing R] [Fintype σ]
    (I : Ideal R) (a : σ → R) (ha : ∀ i, a i ∈ I) (hgen : I ≤ Ideal.span (Set.range a)) :
    ∃ h : Polynomial ℤ,
      I.adicGradedLengthSeries R ℤ * (1 - PowerSeries.X) ^ Fintype.card σ = h.toPowerSeries := by
  classical
  let B := I.AssociatedGraded
  let : AddCommGroup B := inferInstance
  let L (n : ℕ) : I.GradedPiece n →ₗ[R] B := DirectSum.lof R ℕ I.GradedPiece n
  let N (n : ℕ) : Submodule R B := (L n).range
  let e (n : ℕ) : I.GradedPiece n ≃ₗ[R] N n :=
    LinearEquiv.ofInjective (L n) (DirectSum.of_injective n)
  have hN : DirectSum.IsInternal N :=
    TauCeti.DirectSum.isInternal_of_lof e (LinearEquiv.refl R B) (fun _ _ ↦ rfl)
  let ℳ := extendNatGrading N
  let : DirectSum.Decomposition ℳ := (isInternal_extendNatGrading N hN).chooseDecomposition
  let f : MvPolynomial σ R →ₐ[R] B :=
    MvPolynomial.aeval (fun i ↦ Ideal.AssociatedGraded.mk I 1 ⟨a i, by simpa using ha i⟩)
  have hf (p : MvPolynomial σ R) :
      f p = Ideal.AssociatedGraded.mvPolynomialHom I ha (p.map (Ideal.Quotient.mk I)) := by
    rw [Ideal.AssociatedGraded.mvPolynomialHom, ← Ideal.Quotient.algebraMap_eq,
      MvPolynomial.aeval_map_algebraMap]
  have hfSurj : Function.Surjective f := by
    intro b
    obtain ⟨q, hq⟩ := Ideal.AssociatedGraded.mvPolynomialHom_surjective ha hgen b
    obtain ⟨p, hp⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q
    exact ⟨p, (hf p).trans (hp.symm ▸ hq)⟩
  let : Module (MvPolynomial σ R) B := Module.compHom B f.toRingHom
  have : IsScalarTower R (MvPolynomial σ R) B := f.isScalarTower_compHom
  have hAct (p : MvPolynomial σ R) (x : B) : p • x = f p * x := rfl
  have : Module.Finite (MvPolynomial σ R) B := by
    let F : MvPolynomial σ R →ₗ[MvPolynomial σ R] B :=
      { toFun := f, map_add' := map_add f, map_smul' := fun p q ↦ by
          rw [hAct, RingHom.id_apply, smul_eq_mul, map_mul] }
    exact Module.Finite.of_surjective F hfSurj
  have hgraded (i : ℕ) (j : ℤ) (p : MvPolynomial σ R)
      (hp : p ∈ MvPolynomial.homogeneousSubmodule σ R i)
      (m : B) (hm : m ∈ ℳ j) : p • m ∈ ℳ (j + i) := by
    by_cases hj : 0 ≤ j
    · have hm' : m ∈ N j.toNat := by simpa [ℳ, extendNatGrading, hj] using hm
      obtain ⟨u, rfl⟩ := hm'
      have hi : 0 ≤ j + (i : ℤ) := by omega
      have heq : (j + (i : ℤ)).toNat = i + j.toNat := by omega
      have hp' : p.IsHomogeneous i := hp
      have hfp := (hf p).trans (Ideal.AssociatedGraded.mvPolynomialHom_map_of_isHomogeneous ha hp')
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      rw [hAct, hfp]
      change _ * Ideal.AssociatedGraded.mk I j.toNat v ∈ _
      rw [Ideal.AssociatedGraded.mk_mul_mk]
      simp only [ℳ, extendNatGrading, hi, ite_eq_left, heq]
      exact ⟨Submodule.Quotient.mk _, rfl⟩
    · have hm0 : m = 0 := by simpa [ℳ, extendNatGrading, hj] using hm
      rw [hm0, smul_zero]
      exact Submodule.zero_mem _
  obtain ⟨h, hh⟩ := TauCeti.GradedModule.exists_hilbertSeries_mul_one_sub_X_pow (σ := σ) ℳ hgraded 0
  refine ⟨h, ?_⟩
  have hSeries : (PowerSeries.mk fun n : ℕ ↦ ((Module.length R (ℳ (0 + n))).toNat : ℤ)) =
      I.adicGradedLengthSeries R ℤ := by
    ext n
    rw [PowerSeries.coeff_mk, Ideal.coeff_adicGradedLengthSeries, zero_add]
    have hef : Module.length R (ℳ (n : ℤ)) = Module.length R (I.GradedPiece n) := by
      rw [show ℳ (n : ℤ) = N n from extendNatGrading_natCast N n]
      exact (e n).length_eq.symm
    have hTop (n : ℕ) : I ^ n • (⊤ : Submodule R R) = (I ^ n : Ideal R) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [hef, hTop]
    have hSub : (I • (⊤ : Submodule R ↥(I ^ n))) =
        Submodule.comap (I ^ n).subtype (I ^ (n + 1)) := by
      rw [Ideal.smul_top_eq_comap_mul, pow_succ]
    rw [(Submodule.quotEquivOfEq _ _ hSub).length_eq]
  rwa [hSeries] at hh

/-- A finite-colength ideal in a Noetherian ring has an eventual
Hilbert–Samuel polynomial for the quotient lengths of its powers. -/
theorem exists_eventually_eval_hilbertSamuelPolynomial {R : Type*} [CommRing R]
    (I : Ideal R) (hI : I.FG) (hLength : IsFiniteLength R (R ⧸ I)) :
    ∃ q : Polynomial ℚ, ∀ᶠ n : ℕ in atTop,
      q.eval (n : ℚ) = (Module.length R (R ⧸ I ^ (n + 1))).toNat := by
  classical
  obtain ⟨m, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hspan : Ideal.span (Set.range a) = I := ha
  have hgen : I ≤ Ideal.span (Set.range a) := hspan.ge
  have hmem (i : Fin m) : a i ∈ I :=
    hspan ▸ Ideal.subset_span (Set.mem_range_self i)
  obtain ⟨q, hq⟩ := exists_adicGradedLengthSeries_numerator I a hmem hgen
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hmap : PowerSeries.map f (I.adicGradedLengthSeries R ℤ) =
      I.adicGradedLengthSeries R ℚ := by
    ext n
    rw [PowerSeries.coeff_map, Ideal.coeff_adicGradedLengthSeries, Ideal.coeff_adicGradedLengthSeries]
    exact map_natCast f _
  have hq' := congrArg (PowerSeries.map f) hq
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X, hmap,
    ← Polynomial.polynomial_map_coe] at hq'
  have hTop (J : Ideal R) : J • (⊤ : Submodule R R) = J := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hfinite : IsFiniteLength R (R ⧸ (I • (⊤ : Submodule R R))) := by
    rw [hTop]
    exact hLength
  refine ⟨(q.map f).hilbertPoly (Fintype.card (Fin m) + 1), ?_⟩
  filter_upwards [I.eventually_eval_hilbertPoly_eq_of_adicGradedLengthSeries hI hfinite hq'] with n hn
  rwa [hTop] at hn

end GonalityDensity

#print axioms GonalityDensity.exists_adicGradedLengthSeries_numerator

#print axioms GonalityDensity.exists_eventually_eval_hilbertSamuelPolynomial
