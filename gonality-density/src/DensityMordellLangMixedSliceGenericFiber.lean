import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Finiteness of the actual generic fibre of a mixed projection

The base is the rational function field in the prescribed projection
parameters. If the dimension of the affine source is at most the
number of parameters, every surviving prime has dimension exactly
that number. This implies that the generic fibre is finite.
-/

namespace GonalityDensity

open MvPolynomial TauCeti
open scoped TensorProduct nonZeroDivisors

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1150000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option backward.isDefEq.respectTransparency false in
/-- The generic fibre of the projection given by `a` is finite if its
affine source has dimension at most the number of projection parameters.
This includes the whole nonreduced fibre. -/
theorem moduleFinite_mixedSliceGenericFiber_of_dimension_le (a : ι → A)
    (hDim : ringKrullDim A ≤ (Nat.card ι : WithBot ℕ∞)) :
    let B := MvPolynomial ι k
    letI : Algebra B A := (MvPolynomial.aeval (R := k) a).toRingHom.toAlgebra
    Module.Finite (FractionRing B) (FractionRing B ⊗[B] A) := by
  intro B
  letI : Algebra B A := (MvPolynomial.aeval (R := k) a).toRingHom.toAlgebra
  have hTower : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq
    (fun z => ((MvPolynomial.aeval (R := k) a).commutes z).symm)
  let K := FractionRing B
  let C := K ⊗[B] A
  letI : Algebra A C := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid A B⁰
  have hLoc : IsLocalization M C := IsLocalization.tensorRight (S := A) K B⁰
  have hFT : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
  have hFTC : Algebra.FiniteType K C := inferInstance
  have hLower (q : Ideal A) (hq : Disjoint (M : Set A) (q : Set A)) :
      (Nat.card ι : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ q) := by
    have hInd : AlgebraicIndependent k (fun i => Ideal.Quotient.mkₐ k q (a i)) := by
      apply algebraicIndependent_iff.mpr
      intro f hf
      rw [← MvPolynomial.comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem] at hf
      by_contra hn
      have hfm : (algebraMap B A f) ∈ M := Submonoid.mem_map.mpr
        ⟨f, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
      exact Set.disjoint_left.mp hq hfm hf
    exact hInd.natCard_le_ringKrullDim
  let e := IsLocalization.primeSpectrumOrderIso M C
  have hZero : Ring.KrullDimLE 0 C := by
    apply Ring.krullDimLE_zero_iff.mpr
    intro Q hQ
    by_contra hQ'
    obtain ⟨P, hP, hQP⟩ := Ideal.exists_le_maximal Q hQ.ne_top'
    have hlt : (⟨Q, hQ⟩ : PrimeSpectrum C) < ⟨P, hP.isPrime⟩ :=
      lt_of_le_of_ne hQP (fun h => hQ' (show Q.IsMaximal from
        (show Q = P from congrArg PrimeSpectrum.asIdeal h).symm ▸ hP))
    let q := e ⟨Q, hQ⟩
    let p := e ⟨P, hP.isPrime⟩
    have hqp : q.val.asIdeal < p.val.asIdeal := e.strictMono hlt
    have : q.val.asIdeal.IsPrime := q.val.isPrime
    have hAdd : (Nat.card ι : WithBot ℕ∞) + 1 ≤ ringKrullDim (A ⧸ p.val.asIdeal) + 1 :=
      add_le_add (hLower p.val.asIdeal p.property) le_rfl
    have hIneq := hAdd.trans
      ((ringKrullDim_quotient_add_one_le_of_lt hqp).trans
        ((ringKrullDim_quotient_le q.val.asIdeal).trans hDim))
    have hltNat : (Nat.card ι : WithBot ℕ∞) < ((Nat.card ι + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self _
    apply (not_le_of_gt hltNat)
    simpa only [Nat.cast_add, Nat.cast_one] using hIneq
  have hArt : IsArtinianRing K :=
    @DivisionRing.instIsArtinianRing K (FractionRing.field (A := MvPolynomial ι k)).toDivisionRing
  exact @Iff.mpr _ _ (@Module.finite_iff_krullDimLE_zero K C _ _ _ hFTC hArt) hZero

end GonalityDensity

#print axioms GonalityDensity.moduleFinite_mixedSliceGenericFiber_of_dimension_le
