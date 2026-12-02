import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Etale.Basic

/-!
# The local algebra criterion for fibrewise étaleness
-/

open IsLocalRing

namespace GonalityDensity

noncomputable section

universe u

private theorem map_maximalIdeal_of_quotient {A : Type u} [CommRing A] [IsLocalRing A]
    (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    (maximalIdeal A).map (Ideal.Quotient.mk I) = maximalIdeal (A ⧸ I) := by
  rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (maximalIdeal (A ⧸ I))]
  congr 1
  exact (IsLocalRing.eq_maximalIdeal
    (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)).symm

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A flat local algebra upstairs over a Noetherian local base is flat over
an intermediate local algebra if the map of closed fibres is flat. -/
theorem moduleFlat_of_flat_closedFibre
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [IsLocalRing R] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [IsLocalHom (algebraMap R A)] [IsLocalHom (algebraMap A B)] [Module.Flat R B]
    [Module.Flat (A ⧸ (maximalIdeal R).map (algebraMap R A))
      (B ⧸ ((maximalIdeal R).map (algebraMap R A)).map (algebraMap A B))] :
    Module.Flat A B := by
  let I : Ideal A := (maximalIdeal R).map (algebraMap R A)
  have hcomp : IsLocalHom (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R A B]
    infer_instance
  have hI : I.map (algebraMap A B) ≤ (⊥ : Ideal B).jacobson := by
    change ((maximalIdeal R).map (algebraMap R A)).map (algebraMap A B) ≤ _
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R A B]
    rw [Ideal.jacobson_bot, ringJacobson_eq_maximalIdeal]
    exact ((local_hom_tfae (algebraMap R B)).out 1 3 rfl rfl).mp hcomp
  have hSub : (I • (⊤ : Submodule A B)) = (I.map (algebraMap A B)).restrictScalars A :=
    Ideal.smul_top_eq_map I
  let e : (B ⧸ I.map (algebraMap A B)) ≃ₗ[A] (B ⧸ I • (⊤ : Submodule A B)) :=
    Submodule.quotEquivOfEq _ _ hSub.symm
  have e' : (B ⧸ I.map (algebraMap A B)) ≃ₗ[A ⧸ I]
      (B ⧸ I • (⊤ : Submodule A B)) :=
    e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have : Module.Flat (A ⧸ I) (B ⧸ I • (⊤ : Submodule A B)) := .of_linearEquiv e'.symm
  exact Module.Flat.of_flat_quotient_map (R := R) (S := A) (T := B) (M := B)
    (J := maximalIdeal R) hI

set_option backward.isDefEq.respectTransparency false in
/-- For a local homomorphism with separable residual extension, formal
unramifiedness modulo an extended ideal lifts to the original local rings. -/
theorem formallyUnramified_of_formallyUnramified_quotient_map
    {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Algebra.EssFiniteType A B]
    [Algebra.IsSeparable (ResidueField A) (ResidueField B)] (I : Ideal A)
    [IsLocalRing (A ⧸ I)] [IsLocalRing (B ⧸ I.map (algebraMap A B))]
    [Algebra.EssFiniteType (A ⧸ I) (B ⧸ I.map (algebraMap A B))]
    [Algebra.FormallyUnramified (A ⧸ I) (B ⧸ I.map (algebraMap A B))] :
    Algebra.FormallyUnramified A B := by
  let f := algebraMap A B
  let J := I.map f
  let qA := Ideal.Quotient.mk I
  let qB := Ideal.Quotient.mk J
  let g := algebraMap (A ⧸ I) (B ⧸ J)
  have hg : g.comp qA = qB.comp f := by
    ext x
    rfl
  have hgLocal : IsLocalHom g := by
    constructor
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h : IsUnit (qB (f a)) := by
      change IsUnit ((g.comp qA) a) at hx
      rwa [hg] at hx
    have : IsLocalHom qB := IsLocalHom.of_surjective qB Ideal.Quotient.mk_surjective
    exact (isUnit_of_map_unit f a (isUnit_of_map_unit qB (f a) h)).map qA
  have hEq : (maximalIdeal A).map (qB.comp f) = (maximalIdeal B).map qB := by
    rw [← hg, ← Ideal.map_map, map_maximalIdeal_of_quotient,
      Algebra.FormallyUnramified.map_maximalIdeal (R := A ⧸ I), map_maximalIdeal_of_quotient]
  refine Algebra.FormallyUnramified.of_map_maximalIdeal ?_
  have hI : I ≤ maximalIdeal A := by
    exact le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance)
  have hJ : J ≤ maximalIdeal B := (Ideal.map_mono hI).trans
    (((local_hom_tfae f).out 1 3 rfl rfl).mp inferInstance)
  rw [← Ideal.map_map] at hEq
  have h := congrArg (Ideal.comap qB) hEq
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker,
    sup_eq_left.mpr (Ideal.map_mono hI), sup_eq_left.mpr hJ] at h
  exact h

#print axioms moduleFlat_of_flat_closedFibre
#print axioms formallyUnramified_of_formallyUnramified_quotient_map

end
end GonalityDensity
