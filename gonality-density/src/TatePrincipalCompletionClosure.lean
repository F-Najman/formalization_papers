import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.RingTheory.Flat.NonZeroDivisors
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Relative integral closure after principal completion

For a nonzerodivisor, relative integral closedness in its localization survives
completion along that element. A monic equation for a fraction can be lifted to
the original ring modulo a sufficiently large power of its denominator.
-/

open Polynomial

namespace NajmanSupersingular.YOneModel

section

variable {A : Type*} [CommRing A] [IsNoetherianRing A] (t : A)

local notation "I" => Ideal.span (Set.singleton t)
local notation "B" => AdicCompletion I A
local notation "s" => algebraMap A B t
local notation "D" => Localization.Away s

private theorem completedParameter_mem_nonZeroDivisors (ht : t ∈ nonZeroDivisors A) :
    s ∈ nonZeroDivisors B := by
  exact Module.Flat.algebraMap_mem_nonZeroDivisors ht

/-- An element integral over the principal completion and with denominator a power of
the completed parameter belongs to the completion itself. -/
theorem isIntegrallyClosedIn_principalCompletion_away (ht : t ∈ nonZeroDivisors A)
    [IsIntegrallyClosedIn A (Localization.Away t)] : IsIntegrallyClosedIn B D := by
  classical
  have hs := completedParameter_mem_nonZeroDivisors t ht
  have hι : Function.Injective (algebraMap B D) := IsLocalization.injective D
    (Submonoid.powers_le.mpr hs)
  have hιA : Function.Injective (algebraMap A (Localization.Away t)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr ht)
  refine isIntegrallyClosedIn_iff.mpr ⟨hι, ?_⟩
  intro z hz
  by_cases hunit : IsUnit t
  · exact (IsLocalization.atUnit B D s (hunit.map (algebraMap A B))).surjective z
  nontriviality D
  obtain ⟨⟨b, u⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) z
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp u.property
  change IsIntegral B (IsLocalization.mk' D b u) at hz
  change ∃ y, algebraMap B D y = IsLocalization.mk' D b u
  have hu : (u : B) = s ^ m := hm.symm
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨b, ?_⟩
    have h1 : u = 1 := Subtype.ext (by simpa using hu)
    rw [h1, IsLocalization.mk'_one]
  obtain ⟨P, hP, hPz⟩ := hz
  have hPpos : 0 < P.natDegree := hP.natDegree_pos.mpr fun h ↦ by simp [h] at hPz
  let n := m * P.natDegree
  have hn : 0 < n := Nat.mul_pos (Nat.pos_of_ne_zero hm0) hPpos
  have hI : I ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hunit
  have hIn : I ^ n ≠ ⊤ := fun h ↦ hI (top_unique
    (h ▸ (Ideal.pow_le_self (Nat.ne_of_gt hn) : I ^ n ≤ I)))
  have : Nontrivial (A ⧸ I ^ n) := Ideal.Quotient.nontrivial_iff.mpr hIn
  have hmn : m ≤ n := Nat.le_mul_of_pos_right m hPpos
  let f : B →+* A ⧸ I ^ n := AdicCompletion.evalₐ I n
  let g : A →+* A ⧸ I ^ n := Ideal.Quotient.mk (I ^ n)
  have hfg : f.comp (algebraMap A B) = g := by
    ext x
    exact AdicCompletion.evalₐ_of I n x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f b)
  obtain ⟨Q, hQmap, hQdeg, hQ⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).mpr (Polynomial.map_surjective g Ideal.Quotient.mk_surjective (P.map f))) (hP.map f)
  have hQdeg' : Q.natDegree = P.natDegree := hQdeg.trans (hP.natDegree_map f)
  have hscaled : (P.scaleRoots (s ^ m)).eval b = 0 := by
    apply hι
    rw [← eval₂_at_apply, ← aeval_def, map_zero]
    let z' := IsLocalization.mk' D b u
    have he : algebraMap B D (s ^ m) * z' = algebraMap B D b := by
      rw [← hu, mul_comm]
      exact IsLocalization.mk'_spec D _ _
    rw [← he]
    exact scaleRoots_aeval_eq_zero hPz
  have hQscaled : g ((Q.scaleRoots (t ^ m)).eval a) = 0 := by
    have hr : (algebraMap A B) (t ^ m) = s ^ m := map_pow _ _ _
    have hf : f (s ^ m) = g (t ^ m) :=
      (congrArg f hr).symm.trans (RingHom.congr_fun hfg (t ^ m))
    change g a = f b at ha
    rw [← eval₂_at_apply, ← eval_map, map_scaleRoots _ _ _ (by simp [hQ.leadingCoeff]),
      hQmap, ha, ← hf, ← map_scaleRoots _ _ _ (by simp [hP.leadingCoeff]), eval_map,
      eval₂_at_apply, hscaled, map_zero]
  have hQdiv : t ^ n ∣ (Q.scaleRoots (t ^ m)).eval a := by
    have hmem : (Q.scaleRoots (t ^ m)).eval a ∈ I ^ n :=
      (Ideal.Quotient.eq_zero_iff_mem).mp hQscaled
    change (Q.scaleRoots (t ^ m)).eval a ∈ (Ideal.span ({t} : Set A)) ^ n at hmem
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hQdiv
  let T := Localization.Away t
  let v : Submonoid.powers t := ⟨t ^ m, ⟨m, rfl⟩⟩
  let x := IsLocalization.mk' T a v
  have hx : algebraMap A T (t ^ m) * x = algebraMap A T a := by
    rw [mul_comm]
    exact IsLocalization.mk'_spec T _ _
  have heval : Q.aeval x = algebraMap A T c := by
    have hh := scaleRoots_aeval_smul (p := Q) x (t ^ m)
    simp only [Algebra.smul_def, hx] at hh
    rw [aeval_def, eval₂_at_apply, hc, map_mul, ← pow_mul, hQdeg'] at hh
    have hv : IsUnit (algebraMap A T (t ^ n)) := IsLocalization.map_units T
      (⟨t ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers t)
    exact (IsUnit.mul_right_inj hv).mp hh.symm
  have hxint : IsIntegral A x := by
    refine ⟨Q - C c, hQ.sub_of_left ?_, ?_⟩
    · have : Nontrivial A := g.domain_nontrivial
      refine degree_C_le.trans_lt ?_
      rw [degree_eq_natDegree hQ.ne_zero, hQdeg']
      exact_mod_cast hPpos
    · change (aeval x) (Q - C c) = 0
      rw [map_sub, aeval_C, heval, sub_self]
  obtain ⟨r, hr⟩ := (isIntegrallyClosedIn_iff.mp
    (inferInstance : IsIntegrallyClosedIn A T)).2 hxint
  have hprod : t ^ m * r = a := by
    apply hιA
    rw [map_mul, hr, hx]
  have hb : b - algebraMap A B a ∈ (I ^ n).map (algebraMap A B) := by
    rw [← AdicCompletion.ker_evalₐ_eq_map_pow (IsNoetherian.noetherian I), RingHom.mem_ker,
      map_sub]
    exact sub_eq_zero.mpr (ha.symm.trans (RingHom.congr_fun hfg a).symm)
  have hb' : b - algebraMap A B a ∈ (I ^ m).map (algebraMap A B) :=
    Ideal.map_mono (Ideal.pow_le_pow_right hmn) hb
  change b - algebraMap A B a ∈ ((Ideal.span ({t} : Set A)) ^ m).map
    (algebraMap A B) at hb'
  rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton,
    map_pow] at hb'
  obtain ⟨r', hr'⟩ := hb'
  refine ⟨r' + algebraMap A B r, ?_⟩
  apply (IsUnit.mul_left_inj (IsLocalization.map_units D u)).mp
  rw [IsLocalization.mk'_spec, ← map_mul]
  congr 1
  rw [hu, mul_comm (r' + _) _, mul_add, ← hr', ← map_pow, ← map_mul, hprod, sub_add_cancel]

end

#print axioms isIntegrallyClosedIn_principalCompletion_away

end NajmanSupersingular.YOneModel
