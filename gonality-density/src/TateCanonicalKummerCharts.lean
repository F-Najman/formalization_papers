import TateCanonicalEtaleCoefficients
import TateKummerNormalizedCharts

/-!
# Passing normalized Kummer charts to the full canonical formal model
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Polynomial
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

local notation "A" => R⟦X⟧
local notation "D" => PuncturedTateDisk R
local notation "Full" => tateCanonicalFormalModel N R
local notation "C" => TateCanonicalFormalRing N R
local notation "q" => tateCanonicalFormalParameter N R
local notation "Q" => Localization.Away (tateCanonicalFormalParameter N R)
local notation "M" => puncturedTateModularScheme N R
local notation "S" => PuncturedTateModularRing N R
local notation "p" => tateCanonicalFormalStructure N R
local notation "m" => puncturedTateModularStructure N R

local instance canonicalFormalBaseAlg : Algebra A C := (p).sectionsAlgebra ⊤

local instance canonicalFormalPunctureBaseAlg : Algebra A Q :=
  ((algebraMap C Q).comp (algebraMap A C)).toAlgebra

private theorem canonicalFormalAlgebraMap_X :
    algebraMap A C PowerSeries.X = q := by
  rw [Scheme.Hom.algebraMap_sections]
  exact congrArg (fun f : Γ(Spec (.of A), ⊤) ⟶ C ↦ f ((Scheme.ΓSpecIso (.of A)).inv PowerSeries.X))
    ((p).app_eq_appLE (U := ⊤)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Inverting (q) in the full canonical model recovers the actual punctured modular
algebra compatibly with the formal-disk algebra structure. -/
theorem tateCanonicalFormalRing_localization_algEquiv_modularRing_of_signComparison
    [IsNoetherianRing R] [Module.Flat (PrimeToLevelRing N) R]
    (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) : Nonempty (Q ≃ₐ[A] S) := by
  let r := tateFormalDiskPuncture R
  have : IsFinite p := tateCanonicalFormalStructure_finite N R hN
  have : IsAffine Full := isAffine_of_isAffineHom p
  have hp : p = (Full).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
    have halg : CommRingCat.ofHom (algebraMap A C) =
        (Scheme.ΓSpecIso (.of A)).inv ≫ (p).appTop := by
      apply CommRingCat.hom_ext
      rw [CommRingCat.hom_ofHom, Scheme.Hom.algebraMap_sections]
      exact congrArg (fun a : Γ(Spec (.of A), ⊤) ⟶ C ↦
        ((Scheme.ΓSpecIso (.of A)).inv ≫ a).hom) ((p).app_eq_appLE (U := ⊤)).symm
    rw [Scheme.isoSpec_hom, halg, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  obtain ⟨e₀, he₀⟩ := tateCanonicalFormalPuncture_modularIso_of_signComparison N R hN hSign
  obtain ⟨e₁, _, he₁⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct p r
    (.of A) (.of D) (.of C) (Iso.refl _) (Full).isoSpec (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using hp)
    (by change r ≫ 𝟙 _ = 𝟙 _ ≫ r; simp)
  let T := D ⊗[A] C
  let e : M ≅ Spec (.of T) := e₀ ≪≫ e₁
  have hE : e.inv ≫ m =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : D →+* T)) := by
    change e₁.inv ≫ e₀.inv ≫ m = _
    rw [← he₀, Iso.inv_hom_id_assoc]
    simpa only [Iso.refl_inv, Category.comp_id] using he₁
  let h := (Scheme.Γ.mapIso e.symm.op ≪≫ Scheme.ΓSpecIso (.of T)).commRingCatIsoToRingEquiv
  let hD : S ≃ₐ[D] T :=
    { h with
      commutes' x := by
        change ((Scheme.ΓSpecIso (.of T)).hom) (e.inv.appTop ((algebraMap D S) x)) = _
        have hEq : (m).appTop ≫ e.inv.appTop ≫ (Scheme.ΓSpecIso (.of T)).hom =
            (Scheme.ΓSpecIso (.of D)).hom ≫
              CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : D →+* T) := by
          rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hE, Scheme.ΓSpecIso_naturality]
        change (((m).appTop ≫ e.inv.appTop ≫ (Scheme.ΓSpecIso (.of T)).hom)
          ((Scheme.ΓSpecIso (.of D)).inv x)) = _
        rw [hEq, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
        rfl }
  let h' : S ≃ₐ[A] T := hD.restrictScalars A
  let _ : Algebra C T := Algebra.TensorProduct.rightAlgebra
  have htLoc : IsLocalization.Away (algebraMap A C PowerSeries.X) T :=
    IsLocalization.Away.tensorRight (PowerSeries.X : A) D
  rw [canonicalFormalAlgebraMap_X] at htLoc
  let eT : T ≃ₐ[C] Q := IsLocalization.algEquiv (Submonoid.powers q) _ _
  let eTA : T ≃ₐ[A] Q :=
    { eT.toRingEquiv with
      commutes' x := by
        rw [IsScalarTower.algebraMap_apply A C T]
        exact eT.commutes (algebraMap A C x) }
  exact ⟨(h'.trans eTA).symm⟩

/-- The even-level form of the punctured sign comparison result. -/
theorem tateCanonicalFormalRing_localization_algEquiv_modularRing
    [IsNoetherianRing R] [Module.Flat (PrimeToLevelRing N) R]
    (hN : 4 ≤ N) (hEven : 2 ∣ N) : Nonempty (Q ≃ₐ[A] S) :=
  tateCanonicalFormalRing_localization_algEquiv_modularRing_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)

/-- A compatible identification with the normalized puncture gives tame charts on the
actual full formal model under the same local coefficient hypotheses. -/
theorem tateCanonicalFormalRing_has_tameCharts_of_integralClosure_of_signComparison
    [IsDomain R] [IsLocalRing R] [IsRegularRing R]
    [Module.Flat (PrimeToLevelRing N) R] (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R))
    (hClosed : IsIntegralClosure C A Q) :
    IsFiniteProductOfStandardTameCovers A C PowerSeries.X := by
  obtain ⟨e⟩ := tateCanonicalFormalRing_localization_algEquiv_modularRing_of_signComparison N R hN hSign
  let : Algebra C S := (e.toRingHom.comp (algebraMap C Q)).toAlgebra
  have hTower : IsScalarTower A C S := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  have hC : IsIntegralClosure C A S := by
    refine ⟨e.injective.comp hClosed.algebraMap_injective, fun {x} ↦ ?_⟩
    have he : IsIntegral A x ↔ IsIntegral A (e.symm x) :=
      (isIntegral_algHom_iff e.symm.toAlgHom e.symm.injective).symm
    rw [he, hClosed.isIntegral_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change e (algebraMap C Q y) = x
      rw [hy, AlgEquiv.apply_symm_apply]
    · rintro ⟨y, hy⟩
      refine ⟨y, e.injective ?_⟩
      change algebraMap C S y = e (e.symm x)
      rw [hy, AlgEquiv.apply_symm_apply]
  have hNorm := puncturedTateModularIntegralClosure_has_tameCharts_of_signComparison N R hN hSign ζ hζ
  exact hNorm.of_algEquiv (IsIntegralClosure.equiv A (integralClosure A S) S C)

/-- The even-level form of the punctured sign comparison result. -/
theorem tateCanonicalFormalRing_has_tameCharts_of_integralClosure
    [IsDomain R] [IsLocalRing R] [IsRegularRing R]
    [Module.Flat (PrimeToLevelRing N) R] (hN : 4 ≤ N) (hEven : 2 ∣ N)
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R))
    (hClosed : IsIntegralClosure C A Q) :
    IsFiniteProductOfStandardTameCovers A C PowerSeries.X :=
  tateCanonicalFormalRing_has_tameCharts_of_integralClosure_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)
    ζ hζ hClosed

#print axioms tateCanonicalFormalRing_localization_algEquiv_modularRing
#print axioms tateCanonicalFormalRing_localization_algEquiv_modularRing_of_signComparison
#print axioms tateCanonicalFormalRing_has_tameCharts_of_integralClosure
#print axioms tateCanonicalFormalRing_has_tameCharts_of_integralClosure_of_signComparison

end
end NajmanSupersingular.YOneModel
