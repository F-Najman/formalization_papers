import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.RingTheory.Ideal.UFD
import TauCeti.Algebra.Module.FiniteFreeResolution.BaseChange
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.PicardGroup.RankOne
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-! # Factoriality of regular local rings

For Stacks Project tag 0AG0, use Nagata's criterion. A height-one prime in the
localization away from a regular parameter is locally principal by induction.
A finite free resolution of the contracted ideal localizes to a finite free
resolution of this invertible ideal, so it is stably free and hence principal.
The dimension induction adapts the argument in Stacks-in-Lean's
`StacksFrontier/RingTheory/RegularLocalRing/UniqueFactorization.lean`.
-/

open CategoryTheory IsLocalRing TauCeti
open scoped TensorProduct

namespace GonalityDensity

universe u

set_option maxHeartbeats 1200000

private theorem finiteFreeResolutionLE_of_hasProjectiveDimensionLE
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) n →
        TauCeti.Module.HasFiniteFreeResolutionLE R n M := by
  induction n with
  | zero =>
    intro M _ _ _ h
    have : Projective (ModuleCat.of R M) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr h
    have : Module.Projective R M := (IsProjective.iff_projective _).mpr inferInstance
    have : Module.Free R M := Module.free_of_projective_of_isLocalRing
    exact TauCeti.Module.hasFiniteFreeResolutionLE_zero
  | succ n ih =>
    intro M _ _ _ h
    obtain ⟨f, hf, _⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul R M
    have hk := (f.hasProjectiveDimensionLE_succ_iff_ker hf n).mp h
    exact TauCeti.Module.hasFiniteFreeResolutionLE_succ_iff.mpr
      ⟨_, f, hf, ih (LinearMap.ker f) hk⟩

private theorem finiteFreeResolution_of_regularLocalRing {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    TauCeti.Module.HasFiniteFreeResolution R M :=
  ⟨_, finiteFreeResolutionLE_of_hasProjectiveDimensionLE _ M
    (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE_spanFinrank_maximalIdeal
      (ModuleCat.of R M))⟩

private noncomputable def extendedIdealEquiv {R : Type u} [CommRing R]
    (M : Submonoid R) (I : Ideal R) :
    I.map (algebraMap R (Localization M)) ≃ₗ[Localization M] (Localization M ⊗[R] I) :=
  LinearEquiv.ofEq _ _ (Ideal.localized'_eq_map _ M I).symm ≪≫ₗ
    I.localizedEquiv M ≪≫ₗ
    ((IsLocalizedModule.isBaseChange M (Localization M) (LocalizedModule.mkLinearMap M I)).equiv).symm

private theorem projective_ideal_of_locally_principal {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] (I : Ideal A) (hne : I ≠ ⊥)
    (hlocal : ∀ (P : Ideal A) [P.IsMaximal],
      (I.map (algebraMap A (Localization.AtPrime P))).IsPrincipal) :
    Module.Projective A I := by
  have : Module.FinitePresentation A I := Module.finitePresentation_of_finite A I
  apply Module.projective_of_localization_maximal
  intro P hP
  let B := Localization.AtPrime P
  let J := I.map (algebraMap A B)
  have : IsDomain B := IsLocalization.isDomain_of_atPrime B P
  have hJ : J ≠ ⊥ := by
    simpa [J, Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective A B)] using hne
  have : J.IsPrincipal := hlocal P
  let x := Submodule.IsPrincipal.generator J
  have hx : x ≠ 0 := by
    intro h
    apply hJ
    simpa [x, h] using (Submodule.IsPrincipal.span_singleton_generator J).symm
  let e : B ≃ₗ[B] LocalizedModule P.primeCompl I :=
    LinearEquiv.toSpanNonzeroSingleton B B x hx ≪≫ₗ
      LinearEquiv.ofEq _ _ (Submodule.IsPrincipal.span_singleton_generator J) ≪≫ₗ
      LinearEquiv.ofEq _ _ (Ideal.localized'_eq_map B P.primeCompl I).symm ≪≫ₗ
      I.localizedEquiv P.primeCompl
  have : Module.Free B (LocalizedModule P.primeCompl I) := Module.Free.of_equiv e
  infer_instance

private theorem principal_of_extended_ideal_of_locally_principal
    {R : Type u} [CommRing R] [IsRegularLocalRing R] (x : R) (hx : x ≠ 0)
    (I : Ideal (Localization.Away x)) (hne : I ≠ ⊥)
    (hlocal : ∀ (P : Ideal (Localization.Away x)) [P.IsMaximal],
      (I.map (algebraMap _ (Localization.AtPrime P))).IsPrincipal) :
    I.IsPrincipal := by
  let A := Localization.Away x
  have : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  have : IsDomain A := IsLocalization.Away.isDomain A hx
  have : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers x) A inferInstance
  have : Module.Projective A I := projective_ideal_of_locally_principal I hne hlocal
  have : Module.Invertible A I := Ideal.moduleInvertible_of_ne_bot I hne
  let J := I.comap (algebraMap R A)
  have hJ : J.map (algebraMap R A) = I := IsLocalization.map_under (Submonoid.powers x) A I
  have hres : TauCeti.Module.HasFiniteFreeResolution A I :=
    ((finiteFreeResolution_of_regularLocalRing J).baseChange A).of_equiv
      ((extendedIdealEquiv (Submonoid.powers x) J).symm ≪≫ₗ LinearEquiv.ofEq _ _ hJ)
  have : Module.IsStablyFree A I := hres.isStablyFree
  have : Module.Free A I := Module.free_of_isStablyFree_of_invertible A I
  exact (Submodule.free_iff_isPrincipal I).mp inferInstance

private theorem ufd_localizationAway_of_ufd_at_maximal
    {R : Type u} [CommRing R] [IsRegularLocalRing R] (x : R) (hx : x ≠ 0)
    (hlocal : ∀ (P : Ideal (Localization.Away x)) [P.IsMaximal],
      UniqueFactorizationMonoid (Localization.AtPrime P)) :
    UniqueFactorizationMonoid (Localization.Away x) := by
  let A := Localization.Away x
  have : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  have : IsDomain A := IsLocalization.Away.isDomain A hx
  have : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers x) A inferInstance
  apply UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
  intro I hI hheight
  apply principal_of_extended_ideal_of_locally_principal x hx I (I.ne_bot_of_height_eq_one hheight)
  intro P hP
  let B := Localization.AtPrime P
  by_cases hle : I ≤ P
  · have : (I.map (algebraMap A B)).IsPrime :=
      Ideal.isPrime_map_of_isLocalizationAtPrime P hle
    have hdisj : Disjoint (P.primeCompl : Set A) (I : Set A) := by
      simpa [Ideal.primeCompl, ← le_compl_iff_disjoint_left] using hle
    have hh : (I.map (algebraMap A B)).height = 1 :=
      (IsLocalization.height_map_of_disjoint P.primeCompl I hdisj).trans hheight
    let : UniqueFactorizationMonoid B := hlocal P
    exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hh
  · rw [IsLocalization.AtPrime.map_eq_top_of_not_le (S := B) hle]
    infer_instance

private theorem uniqueFactorizationMonoid_regularLocal_dim (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
      ringKrullDim R = (n : WithBot ℕ∞) → UniqueFactorizationMonoid R := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R _ _ hdim
    have : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
    by_cases hR : IsField R
    · let := hR.toField
      infer_instance
    obtain ⟨x, hxm, hx2⟩ :=
      IsConcreteLE.exists_of_lt ((_root_.IsLocalRing.maximalIdeal_sq_lt_maximalIdeal R).mpr hR)
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx2 (Ideal.zero_mem _)
    have := TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx2
    have : IsDomain (R ⧸ Ideal.span {x}) := TauCeti.IsRegularLocalRing.isDomain
    have hxprime : Prime x := (Ideal.span_singleton_prime hx0).mp
      ((Ideal.Quotient.isDomain_iff_prime (I := Ideal.span {x})).mp inferInstance)
    suffices UniqueFactorizationMonoid (Localization.Away x) from
      (UniqueFactorizationMonoid.iff_localizationAway_of_prime hxprime).mpr this
    apply ufd_localizationAway_of_ufd_at_maximal x hx0
    intro P hP
    let A := Localization.Away x
    let q : Ideal R := P.comap (algebraMap R A)
    have : q.IsPrime := inferInstance
    have hxnotq : x ∉ q := by
      intro h
      exact hP.ne_top (P.eq_top_of_isUnit_mem h (IsLocalization.Away.algebraMap_isUnit x))
    have hqlt : q < IsLocalRing.maximalIdeal R :=
      (IsLocalRing.le_maximalIdeal_of_isPrime q).lt_of_ne fun h => hxnotq (h ▸ hxm)
    have hdlt : q.height < ringKrullDim R := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      exact_mod_cast Ideal.height_strict_mono_of_isPrime_of_isPrime hqlt
    let B := Localization.AtPrime q
    have : IsRegularRing R := inferInstance
    have : IsRegularLocalRing B := IsRegularRing.isRegularLocalRing_localization q
    let m := (IsLocalRing.maximalIdeal B).spanFinrank
    have hmEq : ringKrullDim B = (m : WithBot ℕ∞) := by
      simpa [m] using (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)).symm
    have hmn : m < n := by
      have hd : (m : WithBot ℕ∞) < (n : WithBot ℕ∞) := by
        rw [← hmEq, IsLocalization.AtPrime.ringKrullDim_eq_height q B, ← hdim]
        exact hdlt
      exact_mod_cast hd
    have : UniqueFactorizationMonoid B := ih m hmn B hmEq
    have : IsLocalization.AtPrime (Localization.AtPrime P) q :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (Submonoid.powers x) (Localization.AtPrime P) P
    let e := (IsLocalization.algEquiv q.primeCompl B (Localization.AtPrime P)).toRingEquiv
    exact e.toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- A regular local ring is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_of_regularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] : UniqueFactorizationMonoid R :=
  uniqueFactorizationMonoid_regularLocal_dim _ R
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm

#print axioms uniqueFactorizationMonoid_of_regularLocalRing

end GonalityDensity
