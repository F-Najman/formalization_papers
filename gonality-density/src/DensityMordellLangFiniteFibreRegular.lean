import DensityMordellLangIsolatedDeformation
import Mathlib.RingTheory.LocalProperties.Basic

/-! # Flatness in the deformation parameter for a finite affine intersection -/

namespace GonalityDensity

open Ideal IsLocalRing
open scoped Polynomial

/-- In a regular ring whose closed points have height equal to the number
of cuts, a zero-dimensional intersection makes the last equation regular
modulo the earlier equations. -/
theorem last_cut_regular_of_zero_dimensional
    {R : Type*} [CommRing R] [IsRegularRing R] (fs : List R) (t : R)
    (hd : ∀ (p : Ideal R) [p.IsMaximal], p.height = (fs.length + 1 : ℕ))
    [Ring.KrullDimLE 0 (R ⧸ Ideal.ofList (fs ++ [t]))] :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.ofList fs) t) := by
  let I := Ideal.ofList fs
  let J := Ideal.ofList (fs ++ [t])
  have cancel (a : R) (ha : t * a ∈ I) : a ∈ I := by
    apply Ideal.mem_of_localization_maximal
    intro p hp
    let L := Localization.AtPrime p
    let ι := algebraMap R L
    by_cases hI : I ≤ p
    · have hprod : ι t * ι a ∈ I.map ι := (map_mul ι t a) ▸ Ideal.mem_map_of_mem ι ha
      by_cases ht : t ∈ p
      · have hJ : J ≤ p := by
          simpa only [J, Ideal.ofList_append, Ideal.ofList_singleton, sup_le_iff,
            Ideal.span_singleton_le_iff_mem] using And.intro hI ht
        obtain ⟨q,hq,hqp⟩ := Ideal.exists_minimalPrimes_le hJ
        have hqm := (Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal
          (I := J)).mp inferInstance q hq
        have hmin : p ∈ J.minimalPrimes := hqm.eq_of_le hp.ne_top hqp ▸ hq
        let rs := (fs ++ [t]).map ι
        have hr : (Ideal.ofList rs).radical = maximalIdeal L := by
          rw [show Ideal.ofList rs = J.map ι from (Ideal.map_ofList ι _).symm,
            IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes L p J hmin,
            IsLocalization.AtPrime.map_eq_maximalIdeal]
        have hreg := (TauCeti.IsRegularLocalRing.isCohenMacaulay (R := L)).isRegular_of_le_radical
          (rs := rs) (fun r hr' ↦ hr ▸ (Ideal.le_radical (Ideal.subset_span hr')))
          (by rw [← hr]; exact Ideal.radical_mono le_sup_left)
          (by simp [rs, L, Module.supportDim_self_eq_ringKrullDim,
                     IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hd p])
        have hweak : RingTheory.Sequence.IsWeaklyRegular L (fs.map ι ++ [ι t]) := by
          simpa [rs] using hreg.toIsWeaklyRegular
        have hleft := hweak.isLeftRegular_mk_ofList
        rw [← Ideal.map_ofList ι fs] at hleft
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply hleft
        change Ideal.Quotient.mk (I.map ι) (ι t) * Ideal.Quotient.mk (I.map ι) (ι a) = _ * 0
        rw [mul_zero, ← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hprod
      · have hu := IsLocalization.map_units L (⟨t, ht⟩ : p.primeCompl)
        obtain ⟨v,hv⟩ := hu.exists_left_inv
        change v * ι t = 1 at hv
        simpa only [← mul_assoc, hv, one_mul] using (I.map ι).mul_mem_left v hprod
    · simp [IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime p) hI]
  intro a b hab
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
  apply Ideal.Quotient.eq.mpr
  apply cancel
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul,map_sub,mul_sub]
  exact sub_eq_zero.mpr hab

/-- A zero-dimensional special fibre of a square polynomial system suffices
for regularity of the deformation parameter, for arbitrary polynomial lifts. -/
theorem finite_fibre_deformation_parameter_regular {k : Type*} [Field k] {m : ℕ}
    (fs : Fin m → (MvPolynomial (Fin m) k)[X])
    [Module.Finite k (MvPolynomial (Fin m) k ⧸
      Ideal.ofList ((List.ofFn fs).map (Polynomial.evalRingHom 0)))] :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.ofList (List.ofFn fs)) Polynomial.X) := by
  let P := MvPolynomial (Fin m) k
  let J := Ideal.ofList ((List.ofFn fs) ++ [(Polynomial.X : P[X])])
  let A := P[X] ⧸ J
  let I := Ideal.ofList ((List.ofFn fs).map (Polynomial.evalRingHom 0))
  let C : P →+* A := (Ideal.Quotient.mk J).comp Polynomial.C
  have ht : (Polynomial.X : P[X]) ∈ J := Ideal.subset_span (by simp)
  have he (f : P[X]) : C (f.eval 0) = Ideal.Quotient.mk J f := by
    apply Ideal.Quotient.eq.mpr
    have hh : Polynomial.C (f.eval 0) - f ∈ RingHom.ker (Polynomial.evalRingHom 0) := by
      simp [RingHom.mem_ker]
    rw [Polynomial.ker_evalRingHom] at hh
    exact ((Ideal.span_singleton_le_iff_mem J).mpr (by simpa using ht)) hh
  let ψ : P ⧸ I →ₐ[k] A := Ideal.Quotient.liftₐ I
    ((Ideal.Quotient.mkₐ k J).comp (Polynomial.CAlgHom : P →ₐ[k] P[X])) (by
      change I ≤ RingHom.ker C
      apply Ideal.span_le.mpr
      intro x hx
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      change C _ = 0
      rw [show C ((Polynomial.evalRingHom 0) f) = _ from he f]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (List.mem_append_left _ hf)))
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I (f.eval 0), he f⟩
  have : Module.Finite k A := Module.Finite.of_surjective ψ.toLinearMap hψ
  have : Ring.KrullDimLE 0 A := (Module.finite_iff_krullDimLE_zero k A).mp this
  apply last_cut_regular_of_zero_dimensional
  intro p hp
  let e := (MvPolynomial.finSuccEquiv k m).toRingEquiv
  have : (p.comap e).IsMaximal := Ideal.comap_isMaximal_of_surjective e e.surjective
  rw [← e.height_comap p, MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_fin,
    List.length_ofFn]

end GonalityDensity

#print axioms GonalityDensity.last_cut_regular_of_zero_dimensional
#print axioms GonalityDensity.finite_fibre_deformation_parameter_regular
