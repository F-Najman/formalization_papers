import ModularCuspStrictHenselNormal
import ModularJLineQuasiFinite
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# The canonical inverse-j parameter is a nonzerodivisor

On the actual affine infinity chart its restriction to the schematically dense
modular open is invertible, because the latter maps into the finite j-chart.
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

/-- The inverse-j polynomial coordinate on the actual affine infinity chart. -/
def modularInfinityParameter : modularInfinityChartRing N :=
  @algebraMap (infinityPolynomialRing N) (modularInfinityChartRing N) _ _
    (modularInfinityChartRing_algebra N) Polynomial.X

set_option backward.isDefEq.respectTransparency false in
/-- The canonical inverse-j parameter is regular on the arithmetic infinity chart. -/
theorem modularInfinityParameter_mem_nonZeroDivisors (hN : 4 ≤ N) :
    modularInfinityParameter N ∈ nonZeroDivisors (modularInfinityChartRing N) := by
  let Y := normalizedModularJLine N
  let X := modularInfinityChart N
  let A := CommRingCat.of (infinityPolynomialRing N)
  let p := modularInfinityChartStructure N
  let q : X ⟶ Y := pullback.fst _ _
  let i : commonYOne N ⟶ Y := modularToJLineNormalization N
  let a := pullback.fst i q
  let b := pullback.snd i q
  have : IsFinite (modularNormalizationToJLine N) := modularNormalizationToJLine_isFinite N hN
  have : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion (pullback.fst _ _))
  have : IsOpenImmersion i := modularToJLineNormalization_isOpenImmersion N hN
  have : IsAffineHom (i ≫ modularNormalizationToJLine N) := by
    change IsAffineHom (modularToJLineNormalization N ≫ modularNormalizationToJLine N)
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  have : IsAffineHom i := IsAffineHom.of_comp _ (modularNormalizationToJLine N)
  have : IsSchemeTheoreticallyDominant i := inferInstanceAs
    (IsSchemeTheoreticallyDominant (modularToJLineNormalization N))
  have : IsSchemeTheoreticallyDominant b := inferInstanceAs
    (IsSchemeTheoreticallyDominant (pullback.snd i q))
  have hi : Function.Injective b.appTop := b.app_injective ⊤
  apply mem_nonZeroDivisors_of_injective (f := b.appTop.hom) hi
  suffices hh : IsUnit (b.appTop (modularInfinityParameter N)) from hh.mem_nonZeroDivisors
  let r : Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv Polynomial.X
  let U := (Spec A).basicOpen r
  have hU : U = PrimeSpectrum.basicOpen (Polynomial.X : infinityPolynomialRing N) :=
    basicOpen_eq_of_affine (R := A) Polynomial.X
  let j := projectiveLine.polynomialChartι (PrimeToLevelRing N) 1
  let j₀ := projectiveLine.polynomialChartι (PrimeToLevelRing N) 0
  let f := modularNormalizationToJLine N
  have hcomp : b ≫ p ≫ j = a ≫ primeToLevelModularJMap N := by
    calc
      b ≫ p ≫ j = b ≫ q ≫ f := by rw [pullback.condition]
      _ = a ≫ i ≫ f := by rw [← Category.assoc, ← Category.assoc, pullback.condition]
      _ = _ := by rw [Scheme.Hom.toNormalization_fromNormalization]
  have hrange : Set.range (b ≫ p) ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, hU]
    change Polynomial.X ∉ ((b ≫ p) z).asIdeal
    apply (projectiveLine.polynomialChartι_mem_range_iff (PrimeToLevelRing N) 1 ((b ≫ p) z)).mp
    change (b ≫ p ≫ j) z ∈ Set.range j₀
    rw [hcomp]
    dsimp only [primeToLevelModularJMap, projectiveLine.polynomialPoint]
    simp only [Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  let l := IsOpenImmersion.lift U.ι (b ≫ p) hrange
  have hl : l ≫ U.ι = b ≫ p := IsOpenImmersion.lift_fac _ _ _
  have hunit : IsUnit (U.ι.appTop r) := by
    have htop : U.ι.appTop ≫ U.topIso.hom =
        (Spec A).presheaf.map U.leTop.op := by
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
      exact congrArg ((Spec A).presheaf.map) (Subsingleton.elim _ _)
    have hBase : IsUnit ((Spec A).presheaf.map U.leTop.op r) :=
      (Spec A).toRingedSpace.isUnit_res_basicOpen r
    have h := hBase.map U.topIso.inv.hom
    change IsUnit (((Spec A).presheaf.map U.leTop.op ≫ U.topIso.inv) r) at h
    rw [← htop, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
    exact h
  have hm : b.appTop (modularInfinityParameter N) = l.appTop (U.ι.appTop r) := by
    have hpr : modularInfinityParameter N = p.appTop r := by
      change p.appLE ⊤ ⊤ (fun _ _ ↦ trivial) r = p.appTop r
      exact congrArg (fun m : Γ(Spec A, ⊤) ⟶ Γ(X, ⊤) ↦ m r) (p.app_eq_appLE (U := ⊤)).symm
    rw [hpr]
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using
      congrArg (fun a : pullback i q ⟶ Spec A ↦ a.appTop r) hl.symm
  rw [hm]
  exact hunit.map _

/-- The original arithmetic chart is integrally closed in the localization away from its
inverse-j parameter. -/
theorem modularInfinityChartRing_isIntegrallyClosedIn_away (hN : 4 ≤ N) :
    IsIntegrallyClosedIn (modularInfinityChartRing N) (Localization.Away (modularInfinityParameter N)) := by
  let B := modularInfinityChartRing N
  let t := modularInfinityParameter N
  let T := Localization.Away t
  let F := FractionRing B
  have : IsNormalScheme (normalizedModularJLine N) := normalizedModularJLine_normal N hN
  let p : modularInfinityChart N ⟶ normalizedModularJLine N := pullback.fst _ _
  have : IsOpenImmersion p := inferInstance
  have : IsNormalScheme (modularInfinityChart N) := IsNormalScheme.of_isOpenImmersion p
  have : IsFinite (modularNormalizationToJLine N) := modularNormalizationToJLine_isFinite N hN
  have : IsAffine (modularInfinityChart N) := isAffine_of_isAffineHom (modularInfinityChartStructure N)
  have : Module.Finite (infinityPolynomialRing N) B := modularInfinityChartRing_finite N hN
  have : IsNoetherianRing B := IsNoetherianRing.of_finite (infinityPolynomialRing N) B
  have hS : IsNormalScheme (Spec (.of B)) := IsNormalScheme.of_isOpenImmersion
    (modularInfinityChart N).isoSpec.inv
  obtain ⟨hR, hD⟩ :=
    (forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two).mp
      ((isNormalScheme_Spec_iff_forall_localization (.of B)).mp hS)
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_satisfiesSerreR_one_of_satisfiesSerreS_two hR hD
  have ht : Submonoid.powers t ≤ nonZeroDivisors B :=
    Submonoid.powers_le.mpr (modularInfinityParameter_mem_nonZeroDivisors N hN)
  have hinj : Function.Injective (algebraMap B T) := IsLocalization.injective T ht
  let f : T →ₐ[B] F := IsLocalization.liftAlgHom (M := Submonoid.powers t) (S := T)
    (f := Algebra.ofId B F) fun x ↦ IsLocalization.map_units F
      (⟨x.val, ht x.property⟩ : nonZeroDivisors B)
  have hf : Function.Injective f := (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers t) f.toRingHom).mpr fun x y ↦ by
      have hx : f (algebraMap B T x) = algebraMap B F x := f.commutes x
      have hy : f (algebraMap B T y) = algebraMap B F y := f.commutes y
      change (algebraMap B T x = algebraMap B T y) ↔
        f (algebraMap B T x) = f (algebraMap B T y)
      rw [hx, hy, hinj.eq_iff, (IsFractionRing.injective B F).eq_iff]
  refine isIntegrallyClosedIn_iff.mpr ⟨hinj, fun {x} hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp ‹IsIntegrallyClosed B› (hx.map f)
  exact ⟨y, hf ((f.commutes y).trans hy)⟩

#print axioms modularInfinityParameter_mem_nonZeroDivisors
#print axioms modularInfinityChartRing_isIntegrallyClosedIn_away

end
end NajmanSupersingular.YOneModel
