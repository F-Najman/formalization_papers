import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Length preservation from a localization into a transverse local ring -/

namespace GonalityDensity

open IsLocalRing
open scoped TensorProduct

/-- A flat ring map into a local ring preserves lengths of localized ideal
quotients when the corresponding prime extends to the maximal ideal. -/
theorem length_quotient_atPrime_eq_length_quotient_map
    {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (φ : R →+* S) (hφ : φ.Flat) (p : Ideal R) [p.IsPrime]
    (hp : p = (maximalIdeal S).comap φ) (hmax : p.map φ = maximalIdeal S) (I : Ideal R) :
    Module.length (Localization.AtPrime p)
      (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p))) =
    Module.length S (S ⧸ I.map φ) := by
  let A := Localization.AtPrime p
  have hunit (r : p.primeCompl) : IsUnit (φ (r : R)) := by
    have hr : φ (r : R) ∉ maximalIdeal S := by
      intro hr
      exact r.2 (hp.symm ▸ hr)
    by_contra hh
    exact hr ((mem_maximalIdeal (φ (r : R))).mpr (mem_nonunits_iff.mpr hh))
  let f : A →+* S := IsLocalization.lift hunit
  have hcomp : f.comp (algebraMap R A) = φ := IsLocalization.lift_comp hunit
  have hmax' : (maximalIdeal A).map f = maximalIdeal S := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, hcomp, hmax]
  have hLocal : IsLocalHom f := by
    refine ⟨fun a ha ↦ ?_⟩
    by_contra hn
    have hmem : a ∈ maximalIdeal A := (mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr hn)
    have hm := Ideal.mem_map_of_mem f hmem
    rw [hmax'] at hm
    exact (mem_nonunits_iff.mp ((mem_maximalIdeal (f a)).mp hm)) ha
  let : Algebra R S := φ.toAlgebra
  let : Algebra A S := f.toAlgebra
  have hTower : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq fun r ↦
    (DFunLike.congr_fun hcomp r).symm
  have hFlat : Module.Flat A S :=
    (Module.flat_iff_of_isLocalization A p.primeCompl S).mpr hφ
  have hlocal : IsLocalHom (algebraMap A S) := hLocal
  have hmap : (I.map (algebraMap R A)).map (algebraMap A S) = I.map φ := by
    rw [Ideal.map_map]
    exact congrArg (Ideal.map · I) hcomp
  have hres : Module.length S (S ⧸ (maximalIdeal A).map (algebraMap A S)) = 1 := by
    change Module.length S (S ⧸ (maximalIdeal A).map f) = 1
    rw [hmax']
    change Module.length S (ResidueField S) = 1
    rw [Module.length_eq_of_surjective (M := ResidueField S) residue_surjective]
    simp
  calc
    _ = Module.length S (S ⊗[A] (A ⧸ I.map (algebraMap R A))) := by
      rw [IsLocalRing.length_baseChange]
      rw [hres, mul_one]
    _ = _ := by
      rw [← (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S
        (I.map (algebraMap R A))).toLinearEquiv.length_eq, hmap]

end GonalityDensity

#print axioms GonalityDensity.length_quotient_atPrime_eq_length_quotient_map
