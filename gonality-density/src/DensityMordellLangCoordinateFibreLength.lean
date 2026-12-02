import DensityMordellLangIsolatedDeformation
import DensityMordellLangWholeFibreEliminant
import DensityMordellLangResidueCoordinates
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.Algebra.Module.Equiv.Length

/-! # Transport of an isolated intersection to a coordinate projection -/

namespace GonalityDensity

open MvPolynomial
open scoped nonZeroDivisors

/-- Transporting a cut ideal by a ring isomorphism preserves its quotient length. -/
theorem cut_length_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (J : Ideal S) (hJ : J = I.map e) :
    Module.length R (R ⧸ I) = Module.length S (S ⧸ J) := by
  let eqv := Ideal.quotientEquiv I J e hJ
  exact (Module.length_eq_of_surjective (M := R ⧸ I) (Ideal.Quotient.mk_surjective (I := I))).trans
    (eqv.length_self_eq.trans (Module.length_eq_of_surjective (M := S ⧸ J)
      (Ideal.Quotient.mk_surjective (I := J))).symm)

/-- On localizing the ambient ring away from a prime, the cut algebra at
that prime retains its original local length. -/
theorem cut_length_after_localization {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (I p : Ideal R) [p.IsPrime]
    (hdis : Disjoint (M : Set R) (p : Set R)) :
    let q := p.map (algebraMap R S)
    letI : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S p inferInstance hdis
    let L := Localization.AtPrime p
    let U := Localization.AtPrime q
    Module.length L (L ⧸ I.map (algebraMap R L)) =
      Module.length U (U ⧸ (I.map (algebraMap R S)).map (algebraMap S U)) := by
  intro q L U
  have : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S p inferInstance hdis
  have hc : q.under R = p := IsLocalization.under_map_of_isPrime_disjoint M S inferInstance hdis
  have hloc : IsLocalization.AtPrime U p := by
    have aux (a : Ideal R) [a.IsPrime] (ha : q.under R = a) : IsLocalization.AtPrime U a := by
      subst a
      exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M U q
    exact aux p hc
  let e := IsLocalization.algEquiv p.primeCompl L U
  apply cut_length_of_ringEquiv e.toRingEquiv
  change (I.map (algebraMap R S)).map (algebraMap S U) = (I.map (algebraMap R L)).map e.toRingHom
  rw [Ideal.map_map, Ideal.map_map]
  apply congrArg (fun φ : R →+* U ↦ I.map φ)
  apply RingHom.ext
  intro r
  exact (IsScalarTower.algebraMap_apply R S U r).symm.trans (e.commutes r).symm

/-- In a polynomial ring over a field a prime of full coordinate height is maximal. -/
theorem maximal_of_polynomial_full_height {K σ : Type*} [Field K] [Finite σ]
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (hp : p.height = Nat.card σ) : p.IsMaximal := by
  obtain ⟨q,hq,hle⟩ := Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top inferInstance)
  by_contra hn
  have hlt : p < q := lt_of_le_of_ne hle (fun he ↦ hn (he ▸ hq))
  have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hp, MvPolynomial.height_eq_natCard_of_isMaximal] at h
  exact Nat.not_succ_le_self (Nat.card σ) (by exact_mod_cast h)

variable {k σ : Type*} [Field k] {r : ℕ}

local notation "Base" => MvPolynomial (Fin r) k
local notation "ParamField" => FractionRing (MvPolynomial (Fin r) k)
local notation "Orig" => MvPolynomial (σ ⊕ Fin r) k
local notation "Fibre" => MvPolynomial σ (FractionRing (MvPolynomial (Fin r) k))

/-- The natural map to the polynomials of the generic fibre, as a ring map. -/
noncomputable def coordinateFibreHom : Orig →+* Fibre :=
  (MvPolynomial.map (algebraMap Base ParamField)).comp (sumAlgEquiv k σ (Fin r)).toRingEquiv.toRingHom

/-- The multiplicative set consists exactly of the nonzero parameter polynomials. -/
noncomputable def coordinateParameterSet : Submonoid Orig :=
  (Base⁰.map (MvPolynomial.C (σ := σ))).map (sumAlgEquiv k σ (Fin r)).symm.toRingEquiv

set_option linter.style.haveILetI false in
/-- Extending scalars to the parameter function field localizes the original coordinates. -/
theorem coordinateFibre_isLocalization :
    let := (coordinateFibreHom (k := k) (σ := σ) (r := r)).toAlgebra
    IsLocalization (coordinateParameterSet (k := k) (σ := σ) (r := r)) Fibre := by
  letI := (coordinateFibreHom (k := k) (σ := σ) (r := r)).toAlgebra
  letI := MvPolynomial.algebraMvPolynomial (σ := σ) (R := Base) (S := ParamField)
  let e := (sumAlgEquiv k σ (Fin r)).toRingEquiv
  apply IsLocalization.of_ringEquiv_left (M₁ := Base⁰.map (MvPolynomial.C (σ := σ))) e
  · ext x
    change (∃ y, (∃ z, z ∈ Base⁰.map (MvPolynomial.C (σ := σ)) ∧ e.symm z = y) ∧ e y = x) ↔ _
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
      rw [e.apply_symm_apply] at he
      exact he ▸ hz
    · exact fun hx ↦ ⟨e.symm x, ⟨x,hx,rfl⟩, e.apply_symm_apply x⟩
  · exact fun _ ↦ rfl

/-- Algebraically independent parameter coordinates guarantee that the selected
component survives extension to the rational function field in those parameters. -/
theorem coordinateParameterSet_disjoint_of_independent
    (p : Ideal Orig) [p.IsPrime]
    (hi : AlgebraicIndependent k (residueCoordinates p ∘ Sum.inr)) :
    Disjoint (coordinateParameterSet (k := k) (σ := σ) (r := r) : Set Orig) (p : Set Orig) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩ hz
  have he (z : Base) : (sumAlgEquiv k σ (Fin r)).symm (MvPolynomial.C z) =
      MvPolynomial.rename Sum.inr z := by
    apply (sumAlgEquiv k σ (Fin r)).injective
    rw [AlgEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr k σ (Fin r)) z).symm
  change (sumAlgEquiv k σ (Fin r)).symm (MvPolynomial.C g) ∈ p at hz
  rw [he] at hz
  have hgzero : (MvPolynomial.aeval (residueCoordinates p ∘ Sum.inr)) g = 0 := by
    rw [← MvPolynomial.aeval_rename, aeval_residueCoordinates, Ideal.algebraMap_residueField_eq_zero]
    exact hz
  exact (nonZeroDivisors.ne_zero hg) ((algebraicIndependent_iff.mp hi) g hgzero)

/-- Length of the local ring of an affine intersection at a specified prime. -/
noncomputable def localCutIntersectionLength {R : Type*} [CommRing R] (I p : Ideal R) [p.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime p) (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)))

/-- A minimal cut component of full transverse height surviving the parameter
localization becomes an isolated closed point of the generic fibre with its
original intersection multiplicity. -/
theorem coordinateFibre_isolated_with_original_length [Finite σ]
    (I p : Ideal Orig) (hp : p ∈ I.minimalPrimes) (hheight : p.height = Nat.card σ)
    (hdis : Disjoint (coordinateParameterSet (k := k) (σ := σ) (r := r) : Set Orig) (p : Set Orig)) :
    let φ := coordinateFibreHom (k := k) (σ := σ) (r := r)
    let q := p.map φ
    letI : p.IsPrime := hp.isPrime
    ∃ hq : q.IsMaximal, letI : q.IsPrime := hq.isPrime
      q ∈ (I.map φ).minimalPrimes ∧
      localCutIntersectionLength I p = localCutIntersectionLength (I.map φ) q := by
  intro φ q
  have := hp.isPrime
  let := φ.toAlgebra
  let M := coordinateParameterSet (k := k) (σ := σ) (r := r)
  have := coordinateFibre_isLocalization (k := k) (σ := σ) (r := r)
  have : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M Fibre p hp.isPrime hdis
  have hq : q.IsMaximal := maximal_of_polynomial_full_height q
    ((IsLocalization.height_map_of_disjoint M p hdis).trans hheight)
  refine ⟨hq, ?_, cut_length_after_localization (S := Fibre) M I p hdis⟩
  change q ∈ (I.map (algebraMap Orig Fibre)).minimalPrimes
  rw [IsLocalization.minimalPrimes_map M Fibre I]
  change q.under Orig ∈ I.minimalPrimes
  have hc : q.under Orig = p := IsLocalization.under_map_of_isPrime_disjoint M Fibre hp.isPrime hdis
  exact hc.symm ▸ hp

end GonalityDensity

#print axioms GonalityDensity.coordinateFibre_isolated_with_original_length
