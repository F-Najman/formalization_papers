import Theorem13bCuspRelativeCover
import TatePuncturedNormalization
import Mathlib.Algebra.Field.ULift

/-! Standard tame normalization charts for the relative full marking cover of the Tate curve. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Polynomial PowerSeries
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [IsDomain R] [Algebra (PrimeToLevelRing N) R]

local notation "A" => R⟦X⟧
local notation "D" => PuncturedTateDisk R
local notation "K" => FractionRing R⟦X⟧
local notation "B" => standardTameCover A (PowerSeries.X : A) N

omit [NeZero N] [IsDomain R] in
private theorem levelUnit : IsUnit (N : R) := by
  have h : IsUnit (N : PrimeToLevelRing N) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := PrimeToLevelRing N) (N : ℤ)
  simpa only [map_natCast] using h.map (algebraMap (PrimeToLevelRing N) R)

set_option backward.isDefEq.respectTransparency false in
/-- The integral closure of any finite étale algebra on the punctured disk has
standard tame charts if the algebra splits over the fraction field of the period-root disk. -/
theorem puncturedTateIntegralClosure_has_tameCharts_of_split
    [IsLocalRing R] [IsRegularRing R]
    (S : Type) [CommRing S] [Algebra A S] [Algebra D S] [IsScalarTower A D S]
    [Module.Finite D S] [Algebra.Etale D S]
    (hSplit : let := (tateKummerPuncturedFractionRingHom R N (NeZero.ne N)).toAlgebra
              Algebra.IsFiniteSplit K (K ⊗[D] S)) :
    IsFiniteProductOfStandardTameCovers A (integralClosure A S) (PowerSeries.X : A) := by
  let e := tameCuspRootCoverEquiv R (NeZero.ne N)
  let K₀ := ULift.{0} K
  let a : A →+* K := algebraMap A K
  let a₀ : A →+* K₀ := ULift.ringEquiv.symm.toRingHom.comp a
  let d := tateKummerPuncturedFractionRingHom R N (NeZero.ne N)
  let b : B →+* K := a.comp e.toRingHom
  let : Algebra B K := b.toAlgebra
  have hB : IsFractionRing B K := (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := K) e.symm).mp inferInstance
  let : Algebra A K₀ := a₀.toAlgebra
  let e₀ : K ≃ₐ[A] K₀ :=
    { ULift.ringEquiv.symm with commutes' _ := rfl }
  have hK₀ : IsFractionRing A K₀ := IsFractionRing.of_algEquiv e₀
  have hq : (PowerSeries.X : A) ∈ nonZeroDivisors A :=
    mem_nonZeroDivisors_iff_ne_zero.mpr PowerSeries.X_ne_zero
  let : Algebra D K₀ :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (.powers (PowerSeries.X : A))
      (nonZeroDivisors A) (Submonoid.powers_le.mpr hq)
  let : SMul A D := (inferInstance : Algebra A D).toSMul
  let : SMul A K₀ := (inferInstance : Algebra A K₀).toSMul
  let : SMul D K₀ := (inferInstance : Algebra D K₀).toSMul
  have hTower₀ : IsScalarTower A D K₀ :=
    IsLocalization.localization_isScalarTower_of_submonoid_le D K₀ (.powers (PowerSeries.X : A))
      (nonZeroDivisors A) (Submonoid.powers_le.mpr hq)
  let qToT : A →+* A := (PowerSeries.expand N (NeZero.ne N)).toRingHom
  have hExpand : Function.Injective qToT := by
    intro x y hxy
    apply PowerSeries.ext
    intro i
    have hi := congrArg (PowerSeries.coeff (R := R) (N * i)) hxy
    change PowerSeries.coeff (N * i) (PowerSeries.expand N (NeZero.ne N) x) =
      PowerSeries.coeff (N * i) (PowerSeries.expand N (NeZero.ne N) y) at hi
    simpa only [PowerSeries.coeff_expand_mul] using hi
  let aK : A →+* K := a.comp qToT
  have hAK : Function.Injective aK := (IsFractionRing.injective A K).comp hExpand
  let inc : K₀ →+* K :=
    IsLocalization.lift (M := nonZeroDivisors A) (g := aK)
      (IsFractionRing.isUnit_map_of_injective hAK)
  have hInc (x : A) : inc (algebraMap A K₀ x) = aK x := IsLocalization.lift_eq _ _
  have hd (x : A) : d (algebraMap A D x) = aK x :=
    IsLocalization.Away.lift_eq (PowerSeries.X : A) _ _
  let : Algebra A K := aK.toAlgebra
  let : Algebra D K := d.toAlgebra
  let : Algebra K₀ K := inc.toAlgebra
  let : SMul A K := (inferInstance : Algebra A K).toSMul
  let : SMul D K := (inferInstance : Algebra D K).toSMul
  let : SMul K₀ K := (inferInstance : Algebra K₀ K).toSMul
  let : SMul A B := (inferInstance : Algebra A B).toSMul
  let : SMul B K := (inferInstance : Algebra B K).toSMul
  have hA : IsScalarTower A K₀ K := IsScalarTower.of_algebraMap_eq fun x ↦
    (hInc x).symm
  have hD : IsScalarTower D K₀ K := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : A))
    apply RingHom.ext
    intro x
    change d (algebraMap A D x) = inc (algebraMap D K₀ (algebraMap A D x))
    rw [hd, ← IsScalarTower.algebraMap_apply A D K₀]
    exact (hInc x).symm
  have hAB : IsScalarTower A B K := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change a (qToT x) = a (e (algebraMap A B x))
    congr 1
    exact (tameCuspRootCoverHom_algebraMap R (NeZero.ne N) x).symm
  have : Algebra.IsFiniteSplit K (K ⊗[D] S) := hSplit
  exact puncturedTateIntegralClosure_of_kummerSplit R S (integralClosure A S)
    (levelUnit N R) K₀ K

private abbrev basisScheme := (puncturedTateBasisCover N R).left
private abbrev basisStructure : basisScheme N R ⟶ Spec (.of D) := (puncturedTateBasisCover N R).hom

local notation "T" => basisScheme N R
local notation "p" => basisStructure N R

/-- Coordinate algebra of the relative full marking cover of the punctured disk. -/
abbrev PuncturedTateBasisRing := Γ(T, ⊤)

private abbrev basisRingMap : D →+* PuncturedTateBasisRing N R :=
  ((Scheme.ΓSpecIso (.of D)).inv ≫ (p).appTop).hom

instance : Algebra D (PuncturedTateBasisRing N R) := (basisRingMap N R).toAlgebra

instance : Algebra A (PuncturedTateBasisRing N R) :=
  ((basisRingMap N R).comp (algebraMap A D)).toAlgebra

instance : IsScalarTower A D (PuncturedTateBasisRing N R) :=
  IsScalarTower.of_algebraMap_eq' rfl

omit [IsDomain R] in
theorem puncturedTateBasisRing_finite_etale :
    Module.Finite D (PuncturedTateBasisRing N R) ∧ Algebra.Etale D (PuncturedTateBasisRing N R) := by
  have : IsFinite p := (puncturedTateBasisCover_finite_etale N R).1
  have : Etale p := (puncturedTateBasisCover_finite_etale N R).2
  have : IsAffine T := isAffine_of_isAffineHom p
  refine ⟨(p).moduleFinite_appTop rfl, RingHom.Etale.toAlgebra ?_⟩
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
    (HasRingHomProperty.appTop @Etale p inferInstance)

set_option backward.isDefEq.respectTransparency false in
theorem puncturedTateBasisRing_kummer_isFiniteSplit (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let := (tateKummerPuncturedFractionRingHom R N (NeZero.ne N)).toAlgebra
    Algebra.IsFiniteSplit K (K ⊗[D] PuncturedTateBasisRing N R) := by
  let := (tateKummerPuncturedFractionRingHom R N (NeZero.ne N)).toAlgebra
  let S := PuncturedTateBasisRing N R
  let v := tateBasisKummerMap N R
  let g := pullback.snd p v
  have : IsFinite p := (puncturedTateBasisCover_finite_etale N R).1
  have : IsAffine T := isAffine_of_isAffineHom p
  have hp : p = (T).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap D S)) := by
    have ha : CommRingCat.ofHom (algebraMap D S) = (Scheme.ΓSpecIso (.of D)).inv ≫ (p).appTop := rfl
    rw [Scheme.isoSpec_hom, ha, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  obtain ⟨e, _, he⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct p v (.of D) (.of K) (.of S)
    (Iso.refl _) (T).isoSpec (Iso.refl _) (by simpa only [Iso.refl_hom, Category.comp_id] using hp)
    (by change v ≫ 𝟙 _ = 𝟙 _ ≫ v; simp)
  apply tateField_isFiniteSplit_of_SpecSections
  apply tateFieldSections_isFiniteSplit_of_iso g _ e.symm
  · change e.inv ≫ pullback.snd p v = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[D] S))
    simpa only [Iso.refl_inv, Category.comp_id] using he
  · exact puncturedTateBasisCover_kummer_isFiniteSplit N R
      (algebraMap R (FractionRing R)) (IsFractionRing.injective R (FractionRing R)) ζ hζ

/-- Over regular local coefficients containing a primitive level root, the integral closure
of the disk in the full Tate marking algebra is a product of standard tame root charts. -/
theorem puncturedTateBasisIntegralClosure_has_tameCharts [IsLocalRing R] [IsRegularRing R]
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    IsFiniteProductOfStandardTameCovers A
      (integralClosure A (PuncturedTateBasisRing N R)) (PowerSeries.X : A) := by
  have ⟨_, _⟩ := puncturedTateBasisRing_finite_etale N R
  exact puncturedTateIntegralClosure_has_tameCharts_of_split N R _
    (puncturedTateBasisRing_kummer_isFiniteSplit N R ζ hζ)

#print axioms puncturedTateIntegralClosure_has_tameCharts_of_split
#print axioms puncturedTateBasisIntegralClosure_has_tameCharts

end
end NajmanSupersingular.YOneModel
