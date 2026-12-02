import DensityMordellLangTangentProjectionSelection
import DensityMordellLangEtaleFromDifferentialBasis
import Mathlib.RingTheory.Etale.Locus
import TauCeti.RingTheory.Kaehler.Conormal
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.LocalRing.Module

/-! # Bounded normalization with a formally étale branch in the smooth cone stalk -/

namespace GonalityDensity

open MvPolynomial KaehlerDifferential

variable {k σ ι : Type*} [Field k] [CharZero k] [Fintype σ] [Fintype ι]

omit [CharZero k] [Fintype σ] in
theorem span_differentials_localized_polynomial_quotient
    (I : Ideal (MvPolynomial σ k)) (S : Submonoid (MvPolynomial σ k ⧸ I))
    (A : Type*) [CommRing A] [Algebra (MvPolynomial σ k ⧸ I) A] [Algebra k A]
    [IsScalarTower k (MvPolynomial σ k ⧸ I) A] [IsLocalization S A] :
    Submodule.span A (Set.range (fun i : σ ↦ D k A
      (algebraMap (MvPolynomial σ k ⧸ I) A (Ideal.Quotient.mk I (X i))))) = ⊤ := by
  let B := MvPolynomial σ k ⧸ I
  let x (i : σ) : B := Ideal.Quotient.mk I (X i)
  let U := Submodule.span A (Set.range (fun i : σ ↦ D k A (algebraMap B A (x i))))
  let g := KaehlerDifferential.map k k B A
  have hx : Submodule.span B (Set.range (fun i : σ ↦ D k B (x i))) = ⊤ := by
    change Submodule.span B (Set.range (D k B ∘ x)) = ⊤
    rw [Set.range_comp]
    exact TauCeti.KaehlerDifferential.span_image_D_eq_top_of_adjoin_eq_top
      (Ideal.adjoin_range_quotient_mk_X_eq_top I)
  have he : (⊤ : Submodule B Ω[B⁄k]) ≤ (U.restrictScalars B).comap g := by
    rw [← hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change g (D k B (x i)) ∈ U
    rw [KaehlerDifferential.map_D]
    exact Submodule.subset_span (Set.mem_range_self i)
  change U = ⊤
  apply top_unique
  rw [← KaehlerDifferential.span_range_map_derivation_of_isLocalization k B A S]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact he Submodule.mem_top

/-- Formal étaleness in any model of the local ring spreads to a principal
neighborhood for a finite map from a Noetherian ring. -/
theorem exists_etale_open_of_formallyEtale_localization_model
    {P R A : Type*} [CommRing P] [IsNoetherianRing P] [CommRing R] [CommRing A] [Algebra R A]
    (g : P →+* R) (hg : g.Finite) (q : Ideal R) [q.IsPrime] [IsLocalization q.primeCompl A]
    (hétale : letI : Algebra P A := ((algebraMap R A).comp g).toAlgebra
      Algebra.FormallyEtale P A) :
    letI : Algebra P R := g.toAlgebra
    ∃ r : R, r ∉ q ∧ Algebra.Etale P (Localization.Away r) := by
  let : Algebra P R := g.toAlgebra
  let : Algebra P A := ((algebraMap R A).comp g).toAlgebra
  have : IsScalarTower P R A := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let e := (IsLocalization.algEquiv q.primeCompl A (Localization.AtPrime q)).restrictScalars P
  have : Algebra.FormallyEtale P A := hétale
  have : Algebra.IsEtaleAt P q := Algebra.FormallyEtale.of_equiv e
  have : Algebra.FinitePresentation P R := Algebra.FinitePresentation.of_finiteType.mp hg.finiteType
  exact Algebra.exists_etale_of_isEtaleAt q

/-- The differentials of a smooth local algebra with a base-field rational
point are free of rank its local dimension. -/
noncomputable def smooth_rational_local_differential_basis
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [IsLocalRing A]
    [Algebra.EssFiniteType K A] [Algebra.FormallySmooth K A]
    (φ : A →ₐ[K] K) (hφ : RingHom.ker φ = IsLocalRing.maximalIdeal A)
    (n : ℕ) (hdim : ringKrullDim A = n) : Module.Basis (Fin n) A Ω[A⁄K] := by
  classical
  let κ := IsLocalRing.ResidueField A
  let ρ : κ →ₐ[K] K := {
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal A) φ.toRingHom
      (fun z hz ↦ RingHom.mem_ker.mp (hφ.symm ▸ hz)) with
    commutes' := φ.commutes }
  have hρ : Function.Bijective ρ :=
    ⟨ρ.injective, fun z ↦ ⟨algebraMap K κ z, ρ.commutes z⟩⟩
  have : Algebra.FormallyEtale K κ := .of_equiv (AlgEquiv.ofBijective ρ hρ).symm
  have : IsRegularLocalRing A := TauCeti.IsRegularLocalRing.of_formallySmooth (R := K)
  have : Module.Free A Ω[A⁄K] := Module.free_of_projective_of_isLocalRing
  let b := Module.finBasis A Ω[A⁄K]
  have hker : RingHom.ker (algebraMap A κ) = IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue]
  have hsurj : Function.Surjective (algebraMap A κ) := IsLocalRing.residue_surjective
  have hb := KaehlerDifferential.kerCotangentToTensor_bijective_of_formallyEtale
    (R := K) (P := A) (S := κ) hsurj
  let e := Ideal.Cotangent.equivOfEq (IsLocalRing.maximalIdeal A)
    (RingHom.ker (algebraMap A κ)) hker.symm
  let ψ := (kerCotangentToTensor K A κ ∘ₗ e.toLinearMap).extendScalarsOfSurjective hsurj
  have hψ : Function.Bijective ψ := hb.comp e.bijective
  let E := LinearEquiv.ofBijective ψ hψ
  have he := (E.symm).finrank_eq
  have hr := Module.finrank_eq_card_basis (b.baseChange κ)
  have hreg := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := A)).mp inferInstance
  rw [hdim] at hreg
  have hn : Module.finrank κ (IsLocalRing.CotangentSpace A) = n := by exact_mod_cast hreg
  have hn' : Module.finrank A Ω[A⁄K] = n := by
    rw [Fintype.card_fin] at hr
    exact hr.symm.trans (he.trans hn)
  exact Module.finBasisOfFinrankEq A Ω[A⁄K] hn'

/-- Bounded linear normalization of a containing cone can be chosen formally
étale on the local algebra of a rational smooth point of a same-dimensional
component. The local differential basis is indexed by the expected cone dimension. -/
theorem exists_uniform_linear_normalization_formallyEtale_at_rational_stalk (bound n : ℕ) :
    ∃ B : ℕ, ∀ (f : ι → MvPolynomial σ k), (∀ i, ∃ d ≤ bound, (f i).IsHomogeneous d) →
      let J := Ideal.span (Set.range f)
      J ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ J) = n →
      ∀ (I : Ideal (MvPolynomial σ k)), J ≤ I → ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∀ (q : Ideal (MvPolynomial σ k ⧸ I)) [q.IsPrime],
      ∀ (A : Type*) [CommRing A] [IsLocalRing A] [Algebra (MvPolynomial σ k ⧸ I) A] [Algebra k A]
        [IsScalarTower k (MvPolynomial σ k ⧸ I) A] [IsLocalization q.primeCompl A]
        [Algebra.FormallySmooth k A] (φ : A →+* k)
        (_ : RingHom.ker φ = IsLocalRing.maximalIdeal A)
        (_ : Module.Basis (Fin n) A Ω[A⁄k]),
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g ∧
          (let a := ((algebraMap (MvPolynomial σ k ⧸ I) A).comp g.toRingHom)
           letI : Algebra (MvPolynomial (Fin n) k) A := a.toAlgebra
           Algebra.FormallyEtale (MvPolynomial (Fin n) k) A) ∧
          (letI : Algebra (MvPolynomial (Fin n) k) (MvPolynomial σ k ⧸ I) := g.toRingHom.toAlgebra
           ∃ t : MvPolynomial σ k ⧸ I, t ∉ q ∧
             Algebra.Etale (MvPolynomial (Fin n) k) (Localization.Away t)) := by
  classical
  obtain ⟨B,hB⟩ :=
    exists_uniform_linear_normalization_of_bounded_ambient_tangent (k := k) (σ := σ) (ι := ι) bound n
  refine ⟨B, ?_⟩
  intro f hf J hJ hdJ I hJI hdI q _ A _ _ _ _ _ _ _ φ hφ b
  let x (i : σ) : A := algebraMap (MvPolynomial σ k ⧸ I) A (Ideal.Quotient.mk I (X i))
  have hs : Submodule.span A (Set.range (fun i : σ ↦ D k A (x i))) = ⊤ :=
    span_differentials_localized_polynomial_quotient I q.primeCompl A
  let W := evaluatedTangentFrame φ b x
  have hW : Function.Injective W.mulVec := evaluatedTangentFrame_mulVec_injective φ b x hs
  obtain ⟨M,hM,hdet,hfM,hiM⟩ := hB f W hf hW hJ hdJ I hJI hdI
  refine ⟨M,hM,hfM,hiM,?_⟩
  let y (i : Fin n) : A := ∑ j, (M i j : k) • x j
  let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
  have he : (algebraMap (MvPolynomial σ k ⧸ I) A).comp g.toRingHom =
      (MvPolynomial.aeval (R := k) y).toRingHom := by
    let l := IsScalarTower.toAlgHom k (MvPolynomial σ k ⧸ I) A
    change (l.comp g).toRingHom = _
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    change l ((Ideal.Quotient.mkₐ k I) (MvPolynomial.aeval
      (projectionLinearForm (fun i j ↦ (M i j : k))) (X i))) = _
    simp [MvPolynomial.aeval_X, projectionLinearForm, y, x, Algebra.smul_def, l]
  have hEt : letI : Algebra (MvPolynomial (Fin n) k) A :=
      ((algebraMap (MvPolynomial σ k ⧸ I) A).comp g.toRingHom).toAlgebra
      Algebra.FormallyEtale (MvPolynomial (Fin n) k) A := by
    rw [he]
    exact formallyEtale_linear_coordinates_of_evaluated_det φ hφ b x M hdet
  exact ⟨hEt, exists_etale_open_of_formallyEtale_localization_model g.toRingHom hfM q hEt⟩

/-- The basis condition is automatic at a smooth rational maximal point
of an integral cone. -/
theorem exists_uniform_linear_normalization_etale_at_smooth_rational_point (bound n : ℕ) :
    ∃ B : ℕ, ∀ (f : ι → MvPolynomial σ k), (∀ i, ∃ d ≤ bound, (f i).IsHomogeneous d) →
      let J := Ideal.span (Set.range f)
      J ≠ ⊤ → ringKrullDim (MvPolynomial σ k ⧸ J) = n →
      ∀ (I : Ideal (MvPolynomial σ k)) [I.IsPrime], J ≤ I →
        ringKrullDim (MvPolynomial σ k ⧸ I) = n →
      ∀ (q : Ideal (MvPolynomial σ k ⧸ I)) [q.IsMaximal],
      ∀ (A : Type*) [CommRing A] [IsLocalRing A] [Algebra (MvPolynomial σ k ⧸ I) A] [Algebra k A]
        [IsScalarTower k (MvPolynomial σ k ⧸ I) A] [IsLocalization q.primeCompl A]
        [Algebra.FormallySmooth k A] (φ : A →ₐ[k] k),
      ∃ M : Fin n → σ → ℕ, (∀ i j, M i j ≤ B) ∧
        let g := (Ideal.Quotient.mkₐ k I).comp (projectionPullback (fun i j ↦ (M i j : k)))
        g.toRingHom.Finite ∧ Function.Injective g ∧
          (letI : Algebra (MvPolynomial (Fin n) k) (MvPolynomial σ k ⧸ I) := g.toRingHom.toAlgebra
           ∃ t : MvPolynomial σ k ⧸ I, t ∉ q ∧
             Algebra.Etale (MvPolynomial (Fin n) k) (Localization.Away t)) := by
  obtain ⟨B,hB⟩ :=
    exists_uniform_linear_normalization_formallyEtale_at_rational_stalk (k := k) (σ := σ) (ι := ι) bound n
  refine ⟨B, ?_⟩
  intro f hf J hJ hdJ I _ hJI hdI q _ A _ _ _ _ _ _ _ φ
  let R := MvPolynomial σ k ⧸ I
  have : Algebra.EssFiniteType R A := .of_isLocalization A q.primeCompl
  have : Algebra.EssFiniteType k A := .comp k R A
  have hdim : ringKrullDim A = n := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q A,
      TauCeti.height_eq_ringKrullDim_of_isMaximal k q, hdI]
  have hφ : RingHom.ker φ.toRingHom = IsLocalRing.maximalIdeal A := by
    have hm := RingHom.ker_isMaximal_of_surjective φ.toRingHom
      (fun c ↦ ⟨algebraMap k A c, φ.commutes c⟩)
    exact IsLocalRing.eq_maximalIdeal hm
  let b := smooth_rational_local_differential_basis φ hφ n hdim
  obtain ⟨M,hM,hfin,hinj,-,hopen⟩ :=
    hB f hf hJ hdJ I hJI hdI q A φ.toRingHom hφ b
  exact ⟨M,hM,hfin,hinj,hopen⟩

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_linear_normalization_formallyEtale_at_rational_stalk

#print axioms GonalityDensity.exists_uniform_linear_normalization_etale_at_smooth_rational_point
