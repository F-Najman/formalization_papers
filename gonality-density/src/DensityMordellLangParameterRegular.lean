import TauCeti.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Polynomial.Ideal

/-! # The deformation parameter is regular for lifts of a regular sequence -/

namespace GonalityDensity

open Ideal
open scoped Polynomial

/-- Adjoining a lifted equation preserves regularity of the parameter
when the new equation is regular modulo the preceding special equations. -/
private theorem parameter_cancel_adjoin {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (hπ : Function.Surjective π) (t : R) (hker : RingHom.ker π = Ideal.span {t})
    (J : Ideal R) (g : R) (ht : ∀ a, t*a ∈ J → a ∈ J)
    (hg : IsLeftRegular (Ideal.Quotient.mk (J.map π) (π g))) :
    ∀ a, t*a ∈ J ⊔ Ideal.span {g} → a ∈ J ⊔ Ideal.span {g} := by
  intro a ha
  obtain ⟨j,hj,z,hz,he⟩ := Submodule.mem_sup.mp ha
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
  have htπ : π t = 0 := by
    change t ∈ RingHom.ker π
    rw [hker]
    exact Ideal.subset_span (by simp)
  have heπ := congrArg π he
  simp only [map_add, map_mul, htπ, zero_mul] at heπ
  let I := J.map π
  have hj₀ : Ideal.Quotient.mk I (π j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem π hj)
  have hb₀ : Ideal.Quotient.mk I (π b) = 0 := by
    apply hg
    change _ * Ideal.Quotient.mk I (π b) = _ * 0
    simpa only [map_add, map_mul, map_zero, hj₀, zero_add, mul_zero] using congrArg (Ideal.Quotient.mk I) heπ
  obtain ⟨c,hc,hcb⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp (Ideal.Quotient.eq_zero_iff_mem.mp hb₀)
  have hbc : b-c ∈ RingHom.ker π := by
    change π (b-c) = 0
    rw [map_sub,hcb,sub_self]
  rw [hker, Ideal.mem_span_singleton] at hbc
  obtain ⟨v,hv⟩ := hbc
  have hc' : t * (a-g*v) ∈ J := by
    have eq : t * (a-g*v) = j + g*c := by linear_combination -he + g * hv
    rw [eq]
    exact J.add_mem hj (J.mul_mem_left g hc)
  have hh := ht _ hc'
  apply Submodule.mem_sup.mpr
  exact ⟨a-g*v,hh,g*v,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),sub_add_cancel _ _⟩

/-- Lifts of any weakly regular sequence along a quotient by a regular
element give a cut algebra on which that parameter is still a nonzerodivisor. -/
theorem parameter_regular_of_regular_special_equations {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (hπ : Function.Surjective π) (t : R) (hker : RingHom.ker π = Ideal.span {t})
    (ht : IsLeftRegular t) (fs : List R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular S (fs.map π)) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.ofList fs) t) := by
  have hcancel : ∀ a, t*a ∈ Ideal.ofList fs → a ∈ Ideal.ofList fs := by
    induction fs using List.reverseRecOn with
    | nil =>
      intro a ha
      simp only [Ideal.ofList_nil, Ideal.mem_bot] at ha ⊢
      exact ht (ha.trans (mul_zero t).symm)
    | append_singleton fs g ih =>
      rw [List.map_append, List.map_singleton] at hreg
      have hprev := (RingTheory.Sequence.isWeaklyRegular_append_iff _ _ _).mp hreg |>.1
      have hg := hreg.isLeftRegular_mk_ofList
      rw [Ideal.ofList_append,Ideal.ofList_singleton]
      apply parameter_cancel_adjoin π hπ t hker _ g (ih hprev)
      rw [Ideal.map_ofList π fs]
      exact hg
  intro a b hab
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
  apply Ideal.Quotient.eq.mpr
  apply hcancel
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul,map_sub,mul_sub]
  exact sub_eq_zero.mpr hab

/-- In particular every polynomial deformation of a regular special fibre
is torsion-free with respect to the deformation parameter. -/
theorem polynomial_deformation_parameter_regular {A : Type*} [CommRing A] (fs : List A[X])
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (fs.map (Polynomial.evalRingHom 0))) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.ofList fs) (Polynomial.X : A[X])) := by
  apply parameter_regular_of_regular_special_equations (Polynomial.evalRingHom 0) _ _ _ _ _ hreg
  · exact fun a ↦ ⟨Polynomial.C a, Polynomial.eval_C⟩
  · simp [Polynomial.ker_evalRingHom]
  · exact Polynomial.isRegular_X.left

end GonalityDensity

#print axioms GonalityDensity.parameter_regular_of_regular_special_equations
#print axioms GonalityDensity.polynomial_deformation_parameter_regular
