import DensityMordellLangSliceNormForm
import DensityMordellLangDerivativeParameterCuts
import TauCeti.Algebra.Module.Equiv.Length
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # The multiplicity of a component on a generically finite coordinate projection -/

namespace GonalityDensity

open Module MvPolynomial

/-- If a map to a field realizes every field element as a ratio of two
images, the field is the function field of its kernel. The equivalence
agrees with the given map on the original ring. -/
private theorem fraction_equiv_of_ratios {R E : Type*} [CommRing R] [Field E]
    (ρ : R →+* E) (p : Ideal R) [p.IsPrime] (hp : RingHom.ker ρ = p)
    (hrat : ∀ z : E, ∃ u v : R, z = ρ u / ρ v) :
    ∃ h : FractionRing (R ⧸ p) ≃+* E, ∀ x : R,
      h (algebraMap _ _ (Ideal.Quotient.mk p x)) = ρ x := by
  let g := (RingHom.kerLift ρ).comp (Ideal.quotEquivOfEq hp.symm).toRingHom
  have hg : Function.Injective g := (RingHom.kerLift_injective ρ).comp (Ideal.quotEquivOfEq hp.symm).injective
  let f := IsFractionRing.lift (K := FractionRing (R ⧸ p)) hg
  have hmk (u : R) : f (algebraMap _ _ (Ideal.Quotient.mk p u)) = ρ u := by
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨u, v, rfl⟩ := hrat z
    refine ⟨algebraMap _ _ (Ideal.Quotient.mk p u) / algebraMap _ _ (Ideal.Quotient.mk p v), ?_⟩
    rw [map_div₀, hmk, hmk]
  exact ⟨RingEquiv.ofBijective f ⟨f.injective, hf⟩, hmk⟩

private theorem local_cut_length_congr {R : Type*} [CommRing R] (J : Ideal R)
    {p q : Ideal R} [p.IsPrime] [q.IsPrime] (h : p = q) :
    Module.length (Localization.AtPrime p)
      (Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))) =
    Module.length (Localization.AtPrime q)
      (Localization.AtPrime q ⧸ J.map (algebraMap R (Localization.AtPrime q))) := by
  subst q
  rfl

/-- Localizing the cut algebra at the generic parameters preserves the
original local intersection multiplicity of a surviving selected prime.
The residue degree in the finite generic fibre is the field degree of
that component under projection. The factorization keeps the linear-form
parameters indeterminate. -/
theorem genericallyFinite_component_normForm (K R : Type*) [Field K] [Infinite K] [CommRing R]
    (J p : Ideal R) [p.IsPrime] (hJ : J ≤ p) (S : Submonoid (R ⧸ J))
    (hS : Disjoint (S : Set (R ⧸ J)) (p.map (Ideal.Quotient.mk J) : Set (R ⧸ J)))
    [Algebra K (Localization S)] [Module.Finite K (Localization S)]
    {ι : Type*} [Fintype ι] (x : ι → Localization S) :
    let A := R ⧸ J
    let C := Localization S
    let q := (p.map (Ideal.Quotient.mk J)).map (algebraMap A C)
    let L := Localization.AtPrime p
    let e := (Module.length L (L ⧸ J.map (algebraMap R L))).toNat
    (∃ h : FractionRing (R ⧸ p) ≃+* (C ⧸ q), ∀ u : R,
      h (algebraMap _ _ (Ideal.Quotient.mk p u)) =
        Ideal.Quotient.mk q (algebraMap A C (Ideal.Quotient.mk J u))) ∧
    e * Module.finrank K (C ⧸ q) ≤ Module.finrank K C ∧
    (sliceNormPolynomial K (C ⧸ q) x) ^ e ∣ sliceNormPolynomial K C x := by
  classical
  intro A C q L e
  let p₀ := p.map (Ideal.Quotient.mk J)
  have : p₀.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hJ
  have : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S C p₀ inferInstance hS
  have : IsArtinianRing C := IsArtinianRing.of_finite K C
  have : q.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q
  let : Field (C ⧸ q) := Ideal.Quotient.field q
  have hcontract : q.under A = p₀ := IsLocalization.under_map_of_isPrime_disjoint S C inferInstance hS
  have hback : p₀.comap (Ideal.Quotient.mk J) = p := Ideal.comap_map_mk hJ
  let T := Localization.AtPrime q
  have hlocal : IsLocalization.AtPrime T p₀ := by
    have aux (I : Ideal A) [I.IsPrime] (h : q.under A = I) : IsLocalization.AtPrime T I := by
      subst I
      exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S T q
    exact aux p₀ hcontract
  have hlength : Module.length T T = Module.length L (L ⧸ J.map (algebraMap R L)) := by
    calc
      _ = Module.length (Localization.AtPrime p₀) (Localization.AtPrime p₀) :=
        (IsLocalization.algEquiv p₀.primeCompl T (Localization.AtPrime p₀)).toRingEquiv.length_self_eq
      _ = _ := by
        have h := Ideal.length_localization_quotient J p₀
        exact h.trans (local_cut_length_congr J hback)
  have hdeg := residue_charpoly_pow_localLength_dvd K C q (0 : C)
  have hN := Polynomial.natDegree_le_of_dvd hdeg (LinearMap.charpoly_monic _).ne_zero
  have hd := sliceNormPolynomial_local_factor K C q x
  change _ ^ (Module.length T T).toNat ∣ _ at hd
  rw [hlength] at hd
  refine ⟨?_, ?_, hd⟩
  · let ρ := ((Ideal.Quotient.mk q).comp (algebraMap A C)).comp (Ideal.Quotient.mk J)
    have hker : RingHom.ker ρ = p := by
      rw [show ρ = _ from rfl, ← RingHom.comap_ker, ← RingHom.comap_ker, Ideal.mk_ker]
      exact (congrArg (Ideal.comap (Ideal.Quotient.mk J)) hcontract).trans hback
    apply fraction_equiv_of_ratios ρ p hker
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj S y
    obtain ⟨u', hu⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨v', hv⟩ := Ideal.Quotient.mk_surjective v.val
    refine ⟨u', v', ?_⟩
    change Ideal.Quotient.mk q y = Ideal.Quotient.mk q (algebraMap A C (Ideal.Quotient.mk J u')) /
      Ideal.Quotient.mk q (algebraMap A C (Ideal.Quotient.mk J v'))
    rw [hu, hv]
    apply (eq_div_iff ?_).mpr
    · exact (map_mul (Ideal.Quotient.mk q) _ _).symm.trans (congrArg (Ideal.Quotient.mk q) huv)
    · exact ((IsLocalization.map_units C v).map (Ideal.Quotient.mk q)).ne_zero
  · simp only [Polynomial.natDegree_pow, LinearMap.charpoly_natDegree] at hN
    change (Module.length T T).toNat * _ ≤ _ at hN
    rwa [hlength] at hN

open TopologicalSpace
open scoped ENNReal

universe u

/-- On the selected common index component the weighted index forces a
minimum contribution to the degree of every finite generic projection
of the bounded derivative cuts for which the component survives. -/
theorem exists_commonIndexPrime_with_projection_bound
    {k τ : Type*} [Field k] [CharZero k] [Finite τ] {m : ℕ}
    (b : τ → Fin m) (w : Fin m → ℕ) (hw : ∀ j, 0 < w j)
    (θ : ℝ) (hθ : 0 < θ) {P : MvPolynomial τ k} (hP : P ≠ 0)
    (W : IrreducibleCloseds (PrimeSpectrum (MvPolynomial τ k)))
    (hW : (W : Set (PrimeSpectrum (MvPolynomial τ k))) ⊆
      weightedIndexLocus (w ∘ b) (((Nat.card τ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ) P) :
    ∃ (t : ℝ≥0∞) (z : PrimeSpectrum (MvPolynomial τ k)),
      0 < t ∧ (W : Set (PrimeSpectrum (MvPolynomial τ k))) ⊆ closure {z} ∧
      closure ({z} : Set (PrimeSpectrum (MvPolynomial τ k))) ≠ Set.univ ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) t P).minimalPrimes ∧
      z.asIdeal ∈ (weightedIndexIdeal (w ∘ b) (t + ENNReal.ofReal θ) P).minimalPrimes ∧
      ∃ (s : Finset (MvPolynomial τ k)) (c : ℕ → s → ℕ),
        (s : Set _) ⊆ weightedDerivativeSet (w ∘ b) t P ∧
        let d := z.asIdeal.height.toNat
        let I := parameterCutIdeal (fun j : s ↦ j.val) c
        let J := I d
        (∀ i < d, ∑ j, c i j ≤ (I i).minimalPrimes.ncard) ∧
        (∀ (i : Fin d) a, a ∈ (∑ j : s, c i.val j • j.val).support → ∃ v ∈ P.support, a ≤ v) ∧
        z.asIdeal ∈ J.minimalPrimes ∧
        ∀ (S : Submonoid (MvPolynomial τ k ⧸ J)),
          Disjoint (S : Set (MvPolynomial τ k ⧸ J))
            (z.asIdeal.map (Ideal.Quotient.mk J) : Set (MvPolynomial τ k ⧸ J)) →
          ∀ (K : Type u) [Field K] [Infinite K] [Algebra K (Localization S)]
            [Module.Finite K (Localization S)],
            let q := (z.asIdeal.map (Ideal.Quotient.mk J)).map (algebraMap _ (Localization S))
            (θ ^ d * ∏ j : Fin m, (w j : ℝ) ^
              ((coordinateContraction z.asIdeal (coordinateBlockPrefix b ((j : ℕ) + 1))).height.toNat -
                (coordinateContraction z.asIdeal (coordinateBlockPrefix b (j : ℕ))).height.toNat)) *
              (Module.finrank K (Localization S ⧸ q) : ℝ) ≤ Module.finrank K (Localization S) := by
  classical
  obtain ⟨t, z, ht, hWz, hproper, hmin, hdeep, s, c, hs, hc, hsupport, hprime, _, hlen⟩ :=
    exists_commonIndexPrime_with_bounded_derivative_cuts b w hw θ hθ hP W hW
  refine ⟨t, z, ht, hWz, hproper, hmin, hdeep, s, c, hs, hc, hsupport, hprime, ?_⟩
  intro S hS K _ _ _ _
  let J := parameterCutIdeal (fun j : s ↦ j.val) c z.asIdeal.height.toNat
  have ⟨_, hrank, _⟩ := genericallyFinite_component_normForm K (MvPolynomial τ k)
    J z.asIdeal hprime.le S hS (ι := Fin 0) Fin.elim0
  apply (mul_le_mul_of_nonneg_right hlen (Nat.cast_nonneg _)).trans
  exact_mod_cast hrank

end GonalityDensity

#print axioms GonalityDensity.genericallyFinite_component_normForm

#print axioms GonalityDensity.exists_commonIndexPrime_with_projection_bound
