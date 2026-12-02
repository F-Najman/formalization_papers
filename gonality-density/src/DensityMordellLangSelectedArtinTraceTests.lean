import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.RingTheory.Henselian.Radical
import TauCeti.RingTheory.Henselian.Idempotent

namespace GonalityDensity

/-- A separator nonzero at one residue and zero at all others turns the
trace pairings of the entire finite algebra into exact linear tests for
that chosen residue. The algebra can be nonreduced. -/
theorem eq_zero_at_artin_component_iff_trace_tests {K A B : Type*}
    [Field K] [CharZero K] [CommRing A] [Algebra K A] [Module.Finite K A]
    (p : MaximalSpectrum A) (C : A)
    (hC : Ideal.Quotient.mk p.asIdeal C ≠ 0)
    (hC' : ∀ q : MaximalSpectrum A, q ≠ p → Ideal.Quotient.mk q.asIdeal C = 0)
    (u : B → A) (hu : Submodule.span K (Set.range u) = ⊤) (x : A) :
    Ideal.Quotient.mk p.asIdeal x = 0 ↔
      ∀ i, Algebra.trace K A (C * x * u i) = 0 := by
  classical
  letI : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  have hn {a : A} (h : ∀ q : MaximalSpectrum A, Ideal.Quotient.mk q.asIdeal a = 0) :
      a ∈ nilradical A := by
    rw [IsArtinianRing.nilradical_eq_iInf, Ideal.mem_iInf]
    exact fun q ↦ Ideal.Quotient.eq_zero_iff_mem.mp (h q)
  have ht {a : A} (h : a ∈ nilradical A) : Algebra.trace K A a = 0 :=
    (Algebra.isNilpotent_trace_of_isNilpotent (mem_nilradical.mp h)).eq_zero
  constructor
  · intro hx i
    apply ht (hn fun q ↦ ?_)
    by_cases h : q = p
    · subst q
      simp [hx]
    · simp [hC' q h]
  · intro htrace
    by_contra hx
    let F : A →ₗ[K] K := Algebra.traceForm K A (C * x)
    have hspan : Submodule.span K (Set.range u) ≤ F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact htrace i
    have hall (z : A) : Algebra.trace K A (C * x * z) = 0 :=
      hspan (hu.symm ▸ Submodule.mem_top)
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
      ((Ideal.Quotient.mk p.asIdeal (C * x))⁻¹)
    let y := C * x * z
    have hy : Ideal.Quotient.mk p.asIdeal y = 1 := by
      change Ideal.Quotient.mk p.asIdeal (C * x * z) = 1
      rw [map_mul, hz, mul_inv_cancel₀]
      simpa only [map_mul] using mul_ne_zero hC hx
    have hy' (q : MaximalSpectrum A) (hq : q ≠ p) :
        Ideal.Quotient.mk q.asIdeal y = 0 := by
      simp [y, hC' q hq]
    have hnil : y * y - y ∈ nilradical A := by
      apply hn
      intro q
      by_cases hq : q = p
      · subst q
        simp [hy]
      · simp [hy' q hq]
    letI : HenselianRing A (⊥ : Ideal A) :=
      ⟨bot_le, fun f _ a h _ ↦ ⟨a, Ideal.mem_bot.mp h, by simp⟩⟩
    letI : HenselianRing A (nilradical A) :=
      Ideal.henselianRing_radical (⊥ : Ideal A)
    obtain ⟨e, he, hey⟩ :=
      TauCeti.HenselianRing.exists_isIdempotentElem_sub_mem (nilradical A) hnil
    have hte : Algebra.trace K A e = 0 := by
      have hh := ht hey
      rwa [map_sub, hall z, sub_zero] at hh
    have he0 : Algebra.lmul K A e = 0 :=
      LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (he.map (Algebra.lmul K A)) hte
    have h0 : e = 0 := by
      simpa using LinearMap.congr_fun he0 1
    have hm : Ideal.Quotient.mk p.asIdeal (e - y) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (IsArtinianRing.nilradical_eq_iInf A ▸ hey |> Ideal.mem_iInf.mp) p
    simpa [h0, hy] using hm

end GonalityDensity

#print axioms GonalityDensity.eq_zero_at_artin_component_iff_trace_tests
