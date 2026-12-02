import TauCeti.RingTheory.Etale.Reduced
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Smooth.Flat

/-!
# Principal finiteness for affine étale morphisms

A finite-type flat algebra over a domain that is finite at the generic
point is finite on one nonempty principal open. We clear the
denominators of integral equations for a finite set of generators.
-/

open scoped TensorProduct nonZeroDivisors

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false in
/-- An affine flat morphism of finite type which is finite at the generic
point is finite after one nonzero principal localization. -/
theorem exists_finite_away_of_finite_genericAlgebra
    (A B : Type u) [CommRing A] [IsDomain A] [CommRing B]
    [Algebra A B] [Module.Flat A B] [Algebra.FiniteType A B]
    [Module.Finite (FractionRing A) (FractionRing A ⊗[A] B)] :
    ∃ d : A, d ≠ 0 ∧ (Localization.awayMap (algebraMap A B) d).Finite := by
  classical
  let K := FractionRing A
  let E := K ⊗[A] B
  let f : B →ₐ[A] E := Algebra.TensorProduct.includeRight
  have hf : Function.Injective f :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A K)
  have hDen (b : B) : ∃ d : A⁰, IsIntegral A (d.val • b) := by
    have hi : IsIntegral K (f b) := IsIntegral.of_finite K (f b)
    obtain ⟨d, hd⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Rₘ := K) (M := A⁰) (f b) hi
    refine ⟨d, (isIntegral_algHom_iff f hf).mp ?_⟩
    simpa only [map_smul, Submonoid.smul_def] using hd
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  choose a ha using hDen
  let d := ∏ b ∈ s, (a b).val
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ nonZeroDivisors.coe_ne_zero (a b)
  let A' := Localization.Away d
  let B' := Localization.Away (algebraMap A B d)
  let g := Localization.awayMap (algebraMap A B) d
  let : Algebra A' B' := g.toAlgebra
  have ht : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq (by
    intro r
    change algebraMap B B' (algebraMap A B r) = g (algebraMap A A' r)
    exact (IsLocalization.map_eq _ _).symm)
  let j : B →ₐ[A] B' := IsScalarTower.toAlgHom A B B'
  have hgen (b : B) (hb : b ∈ s) : IsIntegral A' (j b) := by
    have hInt₀ : IsIntegral A (j ((a b).val • b)) := (ha b).map j
    have hInt₁ : IsIntegral A' (j ((a b).val • b)) := IsIntegral.tower_top hInt₀
    have hU : IsUnit (algebraMap A A' (a b).val) :=
      IsLocalization.Away.isUnit_of_dvd (x := d) (Finset.dvd_prod_of_mem (fun b ↦ (a b).val) hb)
    obtain ⟨u, hu⟩ := hU
    have hmul : j ((a b).val • b) = algebraMap A' B' (u : A') * j b := by
      rw [map_smul, Algebra.smul_def, hu, ← IsScalarTower.algebraMap_apply A A' B']
    rw [hmul] at hInt₁
    have hProd := (isIntegral_algebraMap (R := A') (A := B') (x := ↑u⁻¹)).mul hInt₁
    rw [← mul_assoc, ← map_mul] at hProd
    simpa using hProd
  have hB (b : B) : IsIntegral A' (j b) := by
    have hb : b ∈ Algebra.adjoin A (s : Set B) := by rw [hs]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem b hb => exact hgen b hb
    | algebraMap x =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A A' B']
      exact isIntegral_algebraMap
    | add _ _ _ _ x y =>
      rw [map_add]
      exact x.add y
    | mul _ _ _ _ x y =>
      rw [map_mul]
      exact x.mul y
  have hIntegral : Algebra.IsIntegral A' B' := by
    constructor
    intro x
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (algebraMap A B d) x
    let v : A'ˣ := (IsLocalization.Away.algebraMap_isUnit (S := A') d).unit
    have hv : (v : A') = algebraMap A A' d :=
      (IsLocalization.Away.algebraMap_isUnit (S := A') d).unit_spec
    have hDenom : algebraMap A' B' (v : A') = algebraMap B B' (algebraMap A B d) := by
      rw [hv, ← IsScalarTower.algebraMap_apply A A' B']
      rfl
    have hb' : algebraMap A' B' (↑(v ^ n) : A') * x = j b := by
      rw [Units.val_pow_eq_pow_val, map_pow, hDenom]
      change (algebraMap B B' (algebraMap A B d)) ^ n * x = algebraMap B B' b
      simpa only [map_pow, mul_comm] using hb
    have hy := (isIntegral_algebraMap (R := A') (A := B') (x := ↑(v ^ n)⁻¹)).mul (hB b)
    have he : (↑(v ^ n)⁻¹ : A') * ↑(v ^ n) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [← hb', ← mul_assoc, ← map_mul, he, map_one, one_mul] at hy
    exact hy
  have hB' : Algebra.FiniteType B B' := inferInstance
  have hA : Algebra.FiniteType A B' :=
    Algebra.FiniteType.trans (S := B) inferInstance hB'
  have hA' : Algebra.FiniteType A' B' := Algebra.FiniteType.of_restrictScalars_finiteType A A' B'
  have hFin : Module.Finite A' B' := Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨hIntegral, hA'⟩
  exact ⟨d, hd, RingHom.finite_algebraMap.mpr hFin⟩

/-- Over a characteristic-zero domain, an affine étale algebra is finite
after inverting one nonzero element. -/
theorem exists_finite_away_of_etale
    (A B : Type u) [CommRing A] [IsDomain A] [CharZero A]
    [CommRing B] [Algebra A B] [Algebra.Etale A B] :
    ∃ d : A, d ≠ 0 ∧ (Localization.awayMap (algebraMap A B) d).Finite := by
  let K := FractionRing A
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  have : Module.Finite K (K ⊗[A] B) :=
    (TauCeti.algebraEtale_iff_finite_and_isReduced.mp inferInstance).1
  exact exists_finite_away_of_finite_genericAlgebra A B

#print axioms exists_finite_away_of_finite_genericAlgebra
#print axioms exists_finite_away_of_etale

end GonalityDensity
