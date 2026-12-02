import Theorem13bArithmetic
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.RingTheory.Etale.IndEtale.Normal
import TauCeti.RingTheory.SerreCondition.Normal

/-! Normality of the actual arithmetic full-level infinity chart and its ind-étale
coefficient base changes. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry TheoremTwelve.ArithmeticFull SectionFive.GoodPrime
open scoped Polynomial TensorProduct

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

universe u

private theorem normal_localizations_indEtale_baseChange {A B S : Type u}
    [CommRing A] [CommRing B] [CommRing S] [Algebra A B] [Algebra A S] [Algebra.IndEtale A S]
    (hB : ∀ p : Ideal B, ∀ [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (B ⊗[A] S)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let C := B ⊗[A] S
  let L := Localization.AtPrime q
  have : Algebra.IndEtale B C := Algebra.IndEtale.baseChange B
  have : Algebra.IndEtale C L := Algebra.IndEtale.of_isLocalization q.primeCompl
  have : Algebra.IndEtale B L := Algebra.IndEtale.comp (R := B) (S := C) L
  have he : (IsLocalRing.maximalIdeal L).under B = q.under B := by
    rw [← Ideal.under_under (B := C), Localization.AtPrime.under_maximalIdeal]
  have transport (p : Ideal B) [p.IsPrime] (hp : p = q.under B) :
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
    subst hp
    exact hB _
  obtain ⟨_, _⟩ := transport ((IsLocalRing.maximalIdeal L).under B) he
  exact ⟨Algebra.IndEtale.isDomain_of_isLocalRing B L,
    Algebra.IndEtale.isIntegrallyClosed_of_isLocalRing B L⟩

private theorem isIntegrallyClosedIn_away_of_normalSpec {B : Type} [CommRing B]
    [IsNoetherianRing B] (hS : IsNormalScheme (Spec (.of B))) (t : B)
    (ht : t ∈ nonZeroDivisors B) : IsIntegrallyClosedIn B (Localization.Away t) := by
  let T := Localization.Away t
  let F := FractionRing B
  obtain ⟨hR, hD⟩ :=
    (forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two).mp
      ((isNormalScheme_Spec_iff_forall_localization (.of B)).mp hS)
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_satisfiesSerreR_one_of_satisfiesSerreS_two hR hD
  have ht : Submonoid.powers t ≤ nonZeroDivisors B :=
    Submonoid.powers_le.mpr (ht)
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

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "F" => fullProjectiveJ N p hg hl

/-- The arithmetic full-level inverse-j chart. -/
abbrev arithmeticFullInfinity :=
  pullback (F).fromNormalization (projectiveLine.polynomialChartι R 1)

/-- The finite morphism to the inverse-j affine line. -/
abbrev arithmeticFullInfinityStructure :
    arithmeticFullInfinity N p hg hl ⟶ Spec (.of R[X]) := pullback.snd _ _

/-- The affine inverse-j chart algebra. -/
abbrev ArithmeticFullInfinityRing := Γ(arithmeticFullInfinity N p hg hl, ⊤)

instance : Algebra R[X] (ArithmeticFullInfinityRing N p hg hl) :=
  ((Scheme.ΓSpecIso (.of R[X])).inv ≫ (arithmeticFullInfinityStructure N p hg hl).appTop).hom.toAlgebra

theorem arithmeticFullInfinityRing_finite :
    Module.Finite R[X] (ArithmeticFullInfinityRing N p hg hl) := by
  let f := arithmeticFullInfinityStructure N p hg hl
  have := compactFull_finite N p hg hl
  have : IsFinite f := inferInstanceAs (IsFinite (pullback.snd (F).fromNormalization
    (projectiveLine.polynomialChartι R 1)))
  have : IsAffine (arithmeticFullInfinity N p hg hl) := isAffine_of_isAffineHom f
  exact f.moduleFinite_appTop rfl

theorem compactFull_normal : IsNormalScheme (compactFull N p hg hl) := by
  let f := (goodPrimeFamily N p hg hl).structureMap
  have : Smooth f := (goodPrimeFamily_smooth N p hg hl).smooth
  have : IsRegular (goodPrimeFamily N p hg hl).base := IsRegular.of_smooth f
  have : IsLocallyNoetherian (goodPrimeFamily N p hg hl).base :=
    LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNormalScheme (goodPrimeFamily N p hg hl).base := inferInstance
  have := fullProjectiveJ_affine N p hg hl
  exact inferInstanceAs (IsNormalScheme (F).normalization)

theorem arithmeticFullInfinityRing_normal :
    IsNormalScheme (Spec (.of (ArithmeticFullInfinityRing N p hg hl))) := by
  let j := projectiveLine.polynomialChartι R 1
  let a := pullback.fst (F).fromNormalization j
  have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst (F).fromNormalization j))
  have := compactFull_normal N p hg hl
  have : IsNormalScheme (arithmeticFullInfinity N p hg hl) := IsNormalScheme.of_isOpenImmersion a
  let f := arithmeticFullInfinityStructure N p hg hl
  have := compactFull_finite N p hg hl
  have : IsFinite f := inferInstanceAs (IsFinite (pullback.snd (F).fromNormalization j))
  have : IsAffine (arithmeticFullInfinity N p hg hl) := isAffine_of_isAffineHom f
  exact IsNormalScheme.of_isOpenImmersion (arithmeticFullInfinity N p hg hl).isoSpec.inv

/-- The arithmetic inverse-j coordinate as a section of the compactification chart. -/
def arithmeticFullInfinityParameter : ArithmeticFullInfinityRing N p hg hl :=
  algebraMap R[X] (ArithmeticFullInfinityRing N p hg hl) Polynomial.X

set_option backward.isDefEq.respectTransparency false in
/-- The canonical inverse-j parameter is regular on the arithmetic infinity chart. -/
theorem arithmeticFullInfinityParameter_mem_nonZeroDivisors :
    arithmeticFullInfinityParameter N p hg hl ∈ nonZeroDivisors (ArithmeticFullInfinityRing N p hg hl) := by
  let Y := compactFull N p hg hl
  let X := arithmeticFullInfinity N p hg hl
  let A := CommRingCat.of (R[X])
  let m := arithmeticFullInfinityStructure N p hg hl
  let q : X ⟶ Y := pullback.fst _ _
  let i : (goodPrimeFamily N p hg hl).base ⟶ Y := (F).toNormalization
  let a := pullback.fst i q
  let b := pullback.snd i q
  have : IsFinite ((F).fromNormalization) := compactFull_finite N p hg hl
  have : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion (pullback.fst _ _))
  have : IsOpenImmersion i := compactFull_openImmersion N p hg hl
  have : IsAffineHom (i ≫ (F).fromNormalization) := by
    change IsAffineHom ((F).toNormalization ≫ (F).fromNormalization)
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact fullProjectiveJ_affine N p hg hl
  have : IsAffineHom ((F).fromNormalization) := inferInstance
  have : IsSeparated ((F).fromNormalization) := IsSeparated.of_isAffineHom _
  have : IsAffineHom i := IsAffineHom.of_comp _ ((F).fromNormalization)
  have : IsSchemeTheoreticallyDominant i := inferInstanceAs
    (IsSchemeTheoreticallyDominant ((F).toNormalization))
  have : IsSchemeTheoreticallyDominant b := inferInstanceAs
    (IsSchemeTheoreticallyDominant (pullback.snd i q))
  have hi : Function.Injective b.appTop := b.app_injective ⊤
  apply mem_nonZeroDivisors_of_injective (f := b.appTop.hom) hi
  suffices hh : IsUnit (b.appTop (arithmeticFullInfinityParameter N p hg hl)) from hh.mem_nonZeroDivisors
  let r : Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv Polynomial.X
  let U := (Spec A).basicOpen r
  have hU : U = PrimeSpectrum.basicOpen (Polynomial.X : R[X]) :=
    basicOpen_eq_of_affine («R» := A) Polynomial.X
  let j := projectiveLine.polynomialChartι R 1
  let j₀ := projectiveLine.polynomialChartι R 0
  let f := (F).fromNormalization
  have hcomp : b ≫ m ≫ j = a ≫ fullProjectiveJ N p hg hl := by
    calc
      b ≫ m ≫ j = b ≫ q ≫ f := by rw [pullback.condition]
      _ = a ≫ i ≫ f := by rw [← Category.assoc, ← Category.assoc, pullback.condition]
      _ = _ := by rw [Scheme.Hom.toNormalization_fromNormalization]
  have hrange : Set.range (b ≫ m) ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, hU]
    change Polynomial.X ∉ ((b ≫ m) z).asIdeal
    apply (projectiveLine.polynomialChartι_mem_range_iff R 1 ((b ≫ m) z)).mp
    change (b ≫ m ≫ j) z ∈ Set.range j₀
    rw [hcomp]
    dsimp only [fullProjectiveJ]
    simp only [Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  let l := IsOpenImmersion.lift U.ι (b ≫ m) hrange
  have hlift : l ≫ U.ι = b ≫ m := IsOpenImmersion.lift_fac _ _ _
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
  have hm : b.appTop (arithmeticFullInfinityParameter N p hg hl) = l.appTop (U.ι.appTop r) := by
    have hpr : arithmeticFullInfinityParameter N p hg hl = m.appTop r := by
      rfl
    rw [hpr]
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using
      congrArg (fun a : pullback i q ⟶ Spec A ↦ a.appTop r) hlift.symm
  rw [hm]
  exact hunit.map _

variable (C : Type) [CommRing C] [Algebra (DVR p) C]

local instance : Algebra R[X] C[X] := Polynomial.algebra R C

/-- Changing the coefficients of the polynomial chart along an ind-étale extension
preserves ind-étaleness. -/
theorem polynomialCoeff_indEtale [Algebra.IndEtale R C] : Algebra.IndEtale R[X] C[X] := by
  have : Algebra.IndEtale R[X] (R[X] ⊗[R] C) := Algebra.IndEtale.baseChange R[X]
  let e : (R[X] ⊗[R] C) ≃ₐ[R[X]] C[X] :=
    Algebra.IsPushout.equiv R R[X] C C[X]
  exact Algebra.IndEtale.of_equiv (S := R[X] ⊗[R] C) e

/-- The inverse-j chart remains normal after an ind-étale coefficient extension, including
the strict henselization of `ℤ_(p)`. -/
theorem arithmeticFullInfinityBaseChange_normal [Algebra.IndEtale R C] :
    IsNormalScheme (Spec (.of (ArithmeticFullInfinityRing N p hg hl ⊗[R[X]] C[X]))) := by
  let A := R[X]
  let B := ArithmeticFullInfinityRing N p hg hl
  let S := C[X]
  have : Algebra.IndEtale A S := polynomialCoeff_indEtale p C
  have hB := arithmeticFullInfinityRing_normal N p hg hl
  apply (isNormalScheme_Spec_iff_forall_localization _).mpr
  exact normal_localizations_indEtale_baseChange (A := A) (B := B) (S := S)
    ((isNormalScheme_Spec_iff_forall_localization _).mp hB)

/-- The arithmetic inverse-j chart after extending the coefficient ring. -/
abbrev ArithmeticFullInfinityRingBaseChange :=
  C[X] ⊗[R[X]] (ArithmeticFullInfinityRing N p hg hl)

local notation "B" => ArithmeticFullInfinityRing N p hg hl
local notation "B₁" => ArithmeticFullInfinityRingBaseChange N p hg hl C

/-- Finiteness of the arithmetic inverse-j chart persists over the enlarged coefficient ring. -/
theorem arithmeticFullInfinityBaseChange_finite : Module.Finite C[X] B₁ := by
  have := arithmeticFullInfinityRing_finite N p hg hl
  exact Module.Finite.base_change R[X] C[X] B

/-- The inverse-j coordinate of the extended arithmetic chart is a nonzerodivisor. -/
theorem arithmeticFullInfinityBaseChange_parameter [Algebra.IndEtale R C] :
    algebraMap C[X] B₁ Polynomial.X ∈ nonZeroDivisors B₁ := by
  let _ : Algebra B B₁ := Algebra.TensorProduct.rightAlgebra
  have : Algebra.IndEtale R[X] C[X] := polynomialCoeff_indEtale p C
  have : Algebra.IndEtale B (B ⊗[R[X]] C[X]) := Algebra.IndEtale.baseChange B
  have : Module.Flat B B₁ :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight R[X] B C[X]).symm.toLinearEquiv
  have h := Module.Flat.algebraMap_mem_nonZeroDivisors (A := B₁)
    (arithmeticFullInfinityParameter_mem_nonZeroDivisors N p hg hl)
  have he : algebraMap B B₁ (arithmeticFullInfinityParameter N p hg hl) =
      algebraMap C[X] B₁ Polynomial.X := by
    rw [arithmeticFullInfinityParameter, ← IsScalarTower.algebraMap_apply R[X] B B₁,
      IsScalarTower.algebraMap_apply R[X] C[X] B₁]
    congr 1
    exact Polynomial.map_X _
  rwa [he] at h

/-- The extended arithmetic inverse-j chart is integrally closed inside its inverse-j
localization. -/
theorem arithmeticFullInfinityBaseChange_isIntegrallyClosedIn_away
    [IsNoetherianRing C] [Algebra.IndEtale R C] :
    IsIntegrallyClosedIn B₁ (Localization.Away (algebraMap C[X] B₁ Polynomial.X)) := by
  let e := Algebra.TensorProduct.comm R[X] B C[X]
  have hS : IsNormalScheme (Spec (.of B₁)) := by
    have := arithmeticFullInfinityBaseChange_normal N p hg hl C
    let i := Spec.map (CommRingCat.ofHom e.toRingHom)
    have : IsIso i := by
      change IsIso (Spec.map (CommRingCat.ofHom e.toRingHom))
      have : IsIso (CommRingCat.ofHom e.toRingHom) :=
        inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.hom)
      infer_instance
    exact IsNormalScheme.of_isOpenImmersion i
  have := arithmeticFullInfinityBaseChange_finite N p hg hl C
  have : IsNoetherianRing B₁ := IsNoetherianRing.of_finite C[X] B₁
  exact isIntegrallyClosedIn_away_of_normalSpec hS _
    (arithmeticFullInfinityBaseChange_parameter N p hg hl C)

#print axioms arithmeticFullInfinityParameter_mem_nonZeroDivisors
#print axioms arithmeticFullInfinityRing_finite
#print axioms compactFull_normal
#print axioms arithmeticFullInfinityBaseChange_normal
#print axioms arithmeticFullInfinityBaseChange_isIntegrallyClosedIn_away

end
end Theorem13
