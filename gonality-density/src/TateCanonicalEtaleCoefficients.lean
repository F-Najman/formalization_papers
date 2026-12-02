import TateCanonicalFormalIntegralClosure
import TateCoefficientPowerSeries
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# Integral closure of the actual canonical Tate disk after étale coefficient extension
-/

open AlgebraicGeometry CategoryTheory Limits
open scoped PowerSeries TensorProduct Polynomial

namespace NajmanSupersingular.YOneModel

noncomputable section

private theorem isIntegrallyClosedIn_localizationAway_of_smooth
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Smooth A B] (a : A)
    [IsIntegrallyClosedIn A (Localization.Away a)] :
    IsIntegrallyClosedIn B (Localization.Away (algebraMap A B a)) := by
  let Q := Localization.Away a
  have h : Algebra.algebraMapSubmonoid B (Submonoid.powers a) =
      Submonoid.powers (algebraMap A B a) := Submonoid.map_powers _ _
  have hLoc : IsLocalization.Away (algebraMap A B a) (B ⊗[A] Q) := by
    change IsLocalization (Submonoid.powers (algebraMap A B a)) (B ⊗[A] Q)
    rw [← h]
    infer_instance
  let e : (B ⊗[A] Q) ≃ₐ[B] Localization.Away (algebraMap A B a) :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap A B a)) _ _
  have hB : IsIntegrallyClosedIn B (B ⊗[A] Q) :=
    TauCeti.Algebra.Smooth.isIntegrallyClosedIn_tensorProduct
  obtain ⟨hinj, hc⟩ := isIntegrallyClosedIn_iff.mp hB
  exact isIntegrallyClosedIn_iff.mpr
    ⟨fun {_ _} he ↦ hinj (e.injective (by simpa only [AlgEquiv.commutes] using he)), fun {z} hz ↦ by
      obtain ⟨b, hb⟩ := hc (IsIntegral.map e.symm.toAlgHom hz)
      refine ⟨b, ?_⟩
      calc
        algebraMap B _ b = e (algebraMap B _ b) := (e.commutes b).symm
        _ = e (e.symm z) := congrArg e hb
        _ = z := e.apply_symm_apply z⟩

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

local notation "Coeff" => PrimeToLevelRing N
local notation "S₀" => tateCanonicalFormalModel N Coeff
local notation "S₁" => tateCanonicalFormalModel N R
local notation "A₀" => TateCanonicalFormalRing N Coeff
local notation "A₁" => TateCanonicalFormalRing N R
local notation "p₀" => tateCanonicalFormalStructure N Coeff
local notation "p₁" => tateCanonicalFormalStructure N R

local instance tateBaseCoefficientAlg : Algebra Coeff⟦X⟧ R⟦X⟧ :=
  tateCoefficientPowerSeriesAlgebra Coeff R

local instance tateFormalArithmeticBaseAlg : Algebra Coeff⟦X⟧ A₀ :=
  (p₀).sectionsAlgebra ⊤

local instance tateFormalExtendedBaseAlg : Algebra R⟦X⟧ A₁ :=
  (p₁).sectionsAlgebra ⊤

private def tateCoefficientDiskMap : Spec (.of R⟦X⟧) ⟶ Spec (.of Coeff⟦X⟧) :=
  Spec.map (CommRingCat.ofHom (algebraMap Coeff⟦X⟧ R⟦X⟧))

omit [NeZero N] in
set_option backward.isDefEq.respectTransparency false in
private theorem tateReciprocalJRingMap_coefficients :
    (algebraMap Coeff⟦X⟧ R⟦X⟧).comp (tateReciprocalJRingMap N Coeff) =
      tateReciprocalJRingMap N R := by
  change (PowerSeries.map (algebraMap Coeff R)).comp (tateReciprocalJRingMap N Coeff) = _
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro b
    change PowerSeries.map (algebraMap Coeff R) (tateReciprocalJRingMap N Coeff (Polynomial.C b)) =
      tateReciprocalJRingMap N R (Polynomial.C b)
    simp only [tateReciprocalJRingMap, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      PowerSeries.C_eq_algebraMap, Algebra.algebraMap_self_apply]
    change PowerSeries.map (algebraMap Coeff R)
      ((tateReciprocalJCoordinate Coeff).substAlgEquiv (algebraMap Coeff Coeff⟦X⟧ b)) =
        (tateReciprocalJCoordinate R).substAlgEquiv
          (algebraMap R R⟦X⟧ (algebraMap Coeff R b))
    rw [AlgEquiv.commutes, AlgEquiv.commutes, ← PowerSeries.C_eq_algebraMap,
      ← PowerSeries.C_eq_algebraMap, PowerSeries.map_C]
  · change PowerSeries.map (algebraMap Coeff R) (tateReciprocalJRingMap N Coeff Polynomial.X) =
      tateReciprocalJRingMap N R Polynomial.X
    simp only [tateReciprocalJRingMap, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_X, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    change PowerSeries.map (algebraMap Coeff R)
      ((tateReciprocalJCoordinate Coeff).substAlgEquiv PowerSeries.X) =
        (tateReciprocalJCoordinate R).substAlgEquiv PowerSeries.X
    rw [map_tateReciprocalJCoordinate, PowerSeries.map_X]

omit [NeZero N] in
theorem tateCoefficientDiskMap_comp :
    tateCoefficientDiskMap N R ≫ tateFormalJMap N Coeff = tateFormalJMap N R := by
  unfold tateFormalJMap tateCoefficientDiskMap
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, tateReciprocalJRingMap_coefficients]

private def tateCanonicalFormalCoefficientMap : S₁ ⟶ S₀ :=
  pullback.lift (pullback.fst _ _) (p₁ ≫ tateCoefficientDiskMap N R) (by
    rw [Category.assoc, tateCoefficientDiskMap_comp, pullback.condition])

private theorem tateCanonicalFormalCoefficientMap_comp :
    tateCanonicalFormalCoefficientMap N R ≫ p₀ = p₁ ≫ tateCoefficientDiskMap N R :=
  pullback.lift_snd _ _ _

/-- Changing coefficients of the Tate disk gives a cartesian square on the actual canonical
full formal model. -/
theorem tateCanonicalFormalCoefficientMap_isPullback :
    IsPullback (tateCanonicalFormalCoefficientMap N R) p₁ p₀ (tateCoefficientDiskMap N R) := by
  refine IsPullback.of_right ?_ (tateCanonicalFormalCoefficientMap_comp N R)
    (IsPullback.of_hasPullback (modularNormalizationToJLine N) (tateFormalJMap N Coeff))
  rw [tateCoefficientDiskMap_comp]
  simpa only [tateCanonicalFormalCoefficientMap, pullback.lift_fst] using
    (IsPullback.of_hasPullback (modularNormalizationToJLine N) (tateFormalJMap N R))

local instance tateCanonicalCoefficientAlgebra : Algebra A₀ A₁ :=
  (tateCanonicalFormalCoefficientMap N R).appTop.hom.toAlgebra

local instance tateFormalArithmeticRightAlgebra : Algebra A₀ (R⟦X⟧ ⊗[Coeff⟦X⟧] A₀) :=
  Algebra.TensorProduct.rightAlgebra

set_option backward.isDefEq.respectTransparency false in
private theorem tateCanonicalFormalCoefficientEquiv (hN : 4 ≤ N) :
    ∃ e : A₁ ≃ₐ[A₀] (R⟦X⟧ ⊗[Coeff⟦X⟧] A₀), ∀ r : R⟦X⟧,
      e (algebraMap R⟦X⟧ A₁ r) = Algebra.TensorProduct.includeLeftRingHom r := by
  let C := CommRingCat.of Coeff⟦X⟧
  let D := CommRingCat.of R⟦X⟧
  let T := CommRingCat.of A₀
  have hp0 : IsFinite p₀ := tateCanonicalFormalStructure_finite N Coeff hN
  have : IsAffine S₀ := isAffine_of_isAffineHom p₀
  have hp : p₀ = (S₀).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap C T)) := by
    have halg : CommRingCat.ofHom (algebraMap C T) = (Scheme.ΓSpecIso C).inv ≫ (p₀).appTop := by
      apply CommRingCat.hom_ext
      rw [CommRingCat.hom_ofHom, Scheme.Hom.algebraMap_sections]
      exact congrArg (fun a : Γ(Spec C, ⊤) ⟶ T ↦ ((Scheme.ΓSpecIso C).inv ≫ a).hom)
        ((p₀).app_eq_appLE (U := ⊤)).symm
    rw [Scheme.isoSpec_hom, halg, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let v := tateCoefficientDiskMap N R
  let j := tateCanonicalFormalCoefficientMap N R
  have hj : IsPullback j p₁ p₀ v := tateCanonicalFormalCoefficientMap_isPullback N R
  obtain ⟨k, hk₀, hk₁⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct p₀ v C D T
    (Iso.refl _) (S₀).isoSpec (Iso.refl _) (by simpa only [Iso.refl_hom, Category.comp_id] using hp)
    (by change v ≫ 𝟙 _ = 𝟙 _ ≫ v; simp)
  let E : S₁ ≅ Spec (.of (D ⊗[C] T)) := hj.isoPullback ≪≫ k
  have hE₀ : E.inv ≫ j = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : T →ₐ[C] D ⊗[C] T).toRingHom) ≫ (S₀).isoSpec.inv := by
    change (k.inv ≫ hj.isoPullback.inv) ≫ j = _
    rw [Category.assoc, hj.isoPullback_inv_fst, hk₀]
  have hE₁ : E.inv ≫ p₁ = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : D →+* D ⊗[C] T)) := by
    change (k.inv ≫ hj.isoPullback.inv) ≫ p₁ = _
    rw [Category.assoc, hj.isoPullback_inv_snd, hk₁, Iso.refl_inv, Category.comp_id]
  let e := (Scheme.Γ.mapIso E.symm.op ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
  let eA : A₁ ≃ₐ[A₀] (D ⊗[C] T) :=
    { __ := e
      commutes' x := by
        change (Scheme.ΓSpecIso _).hom (E.inv.appTop (j.appTop x)) = _
        have H := congrArg (fun f : Spec (.of (D ⊗[C] T)) ⟶ S₀ ↦ f.appTop) hE₀
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at H
        have hs : (S₀).isoSpec.inv.appTop = (Scheme.ΓSpecIso T).inv :=
          Scheme.isoSpec_inv_appTop _
        rw [hs] at H
        erw [← Scheme.ΓSpecIso_inv_naturality] at H
        change (Scheme.ΓSpecIso _).hom ((j.appTop ≫ E.inv.appTop) x) = _
        rw [H, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
        rfl }
  refine ⟨eA, fun r ↦ ?_⟩
  change (Scheme.ΓSpecIso _).hom (E.inv.appTop ((algebraMap R⟦X⟧ A₁) r)) = _
  have halg : (algebraMap R⟦X⟧ A₁) r = (p₁).appTop ((Scheme.ΓSpecIso D).inv r) := by
    rw [Scheme.Hom.algebraMap_sections]
    exact congrArg (fun a : Γ(Spec D, ⊤) ⟶ A₁ ↦ a ((Scheme.ΓSpecIso D).inv r))
      ((p₁).app_eq_appLE (U := ⊤)).symm
  rw [halg]
  have hT : (p₁).appTop ≫ E.inv.appTop ≫ (Scheme.ΓSpecIso _).hom =
      (Scheme.ΓSpecIso D).hom ≫ CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : D →+* D ⊗[C] T) := by
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hE₁, Scheme.ΓSpecIso_naturality]
  change (((p₁).appTop ≫ E.inv.appTop ≫ (Scheme.ΓSpecIso _).hom)
    ((Scheme.ΓSpecIso D).inv r)) = _
  rw [hT, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  rfl

local notation "q₀" => tateCanonicalFormalParameter N Coeff
local notation "q₁" => tateCanonicalFormalParameter N R

private theorem tateCanonicalCoefficientAlgebra_parameter :
    algebraMap A₀ A₁ q₀ = q₁ := by
  let r := CommRingCat.ofHom (algebraMap Coeff⟦X⟧ R⟦X⟧)
  have h := congrArg (fun f : S₁ ⟶ Spec (.of Coeff⟦X⟧) ↦ f.appTop)
    (tateCanonicalFormalCoefficientMap_comp N R)
  change ((tateCanonicalFormalCoefficientMap N R ≫ p₀).appTop) =
    (p₁ ≫ Spec.map r).appTop at h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
  change (((p₀).appTop ≫ (tateCanonicalFormalCoefficientMap N R).appTop)
      ((Scheme.ΓSpecIso (.of Coeff⟦X⟧)).inv PowerSeries.X)) =
    (p₁).appTop ((Scheme.ΓSpecIso (.of R⟦X⟧)).inv PowerSeries.X)
  rw [h, CommRingCat.comp_apply]
  have he := congrArg (fun f : CommRingCat.of Coeff⟦X⟧ ⟶ Γ(Spec (.of R⟦X⟧), ⊤) ↦ f PowerSeries.X)
    (Scheme.ΓSpecIso_inv_naturality r).symm
  change (Spec.map r).appTop ((Scheme.ΓSpecIso (.of Coeff⟦X⟧)).inv PowerSeries.X) =
    (Scheme.ΓSpecIso (.of R⟦X⟧)).inv (r PowerSeries.X) at he
  rw [he]
  have hr : r PowerSeries.X = PowerSeries.X := PowerSeries.map_X (algebraMap Coeff R)
  rw [hr]

local instance tateFormalPunctureExtendedBaseAlg :
    Algebra R⟦X⟧ (Localization.Away q₁) :=
  ((algebraMap A₁ _).comp (algebraMap R⟦X⟧ A₁)).toAlgebra

/-- The actual full canonical chart is the integral closure inside its puncture after a
finite free étale change of the arithmetic coefficients. -/
theorem tateCanonicalFormalRing_isIntegralClosure_of_etale_coefficients
    [Module.Free Coeff R] [Module.Finite Coeff R] [Algebra.Etale Coeff R] (hN : 4 ≤ N) :
    IsIntegralClosure A₁ R⟦X⟧ (Localization.Away q₁) := by
  have : Algebra.Etale Coeff⟦X⟧ R⟦X⟧ :=
    Algebra.Etale.of_equiv (A := Coeff⟦X⟧ ⊗[Coeff] R)
      (tateCoefficientPowerSeriesEquivOverDisk Coeff R)
  obtain ⟨e, _⟩ := tateCanonicalFormalCoefficientEquiv N R hN
  have : Algebra.Etale A₀ (R⟦X⟧ ⊗[Coeff⟦X⟧] A₀) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.commRight Coeff⟦X⟧ A₀ R⟦X⟧)
  have : Algebra.Etale A₀ A₁ := Algebra.Etale.of_equiv e.symm
  have : IsIntegrallyClosedIn A₀ (Localization.Away q₀) :=
    tateCanonicalFormalRing_isIntegrallyClosedIn_puncture_of_completion N hN
      (tateCanonicalFormalRing_equiv_arithmeticCompletion N hN)
  have hClosed := isIntegrallyClosedIn_localizationAway_of_smooth (B := A₁) q₀
  rw [tateCanonicalCoefficientAlgebra_parameter] at hClosed
  have : IsFinite p₁ := tateCanonicalFormalStructure_finite N R hN
  have : IsAffine S₁ := isAffine_of_isAffineHom p₁
  have : Module.Finite R⟦X⟧ A₁ := by
    apply (p₁).moduleFinite_appTop
    rw [Scheme.Hom.algebraMap_sections]
    exact congrArg (fun a : Γ(Spec (.of R⟦X⟧), ⊤) ⟶ A₁ ↦
      ((Scheme.ΓSpecIso (.of R⟦X⟧)).inv ≫ a).hom) ((p₁).app_eq_appLE (U := ⊤)).symm
  obtain ⟨hInjective, hClosed⟩ := isIntegrallyClosedIn_iff.mp hClosed
  have hcomp : algebraMap R⟦X⟧ (Localization.Away q₁) =
      (algebraMap A₁ (Localization.Away q₁)).comp (algebraMap R⟦X⟧ A₁) := rfl
  refine ⟨hInjective, fun {x} ↦ ⟨?_, ?_⟩⟩
  · intro hx
    change (algebraMap R⟦X⟧ (Localization.Away q₁)).IsIntegralElem x at hx
    rw [hcomp] at hx
    exact hClosed (RingHom.IsIntegralElem.of_comp hx)
  · rintro ⟨c, rfl⟩
    have hc : (algebraMap R⟦X⟧ A₁).IsIntegralElem c :=
      IsIntegral.of_finite (R := R⟦X⟧) c
    change (algebraMap R⟦X⟧ (Localization.Away q₁)).IsIntegralElem _
    rw [hcomp]
    exact RingHom.IsIntegralElem.map hc _

/-- Cyclotomic arithmetic coefficients used to adjoin a primitive level root. -/
abbrev cyclotomicTateCoefficients :=
  AdjoinRoot (Polynomial.cyclotomic N Coeff)

/-- The actual full canonical chart is integrally closed in the required sense
over the particular arithmetic coefficient algebra which adjoins a primitive level root. -/
theorem tateCanonicalFormalRing_isIntegralClosure_cyclotomic (hN : 4 ≤ N) :
    IsIntegralClosure (TateCanonicalFormalRing N (cyclotomicTateCoefficients N))
      (cyclotomicTateCoefficients N)⟦X⟧
      (Localization.Away (tateCanonicalFormalParameter N (cyclotomicTateCoefficients N))) := by
  have hunit : IsUnit (N : Coeff) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := Coeff) (N : ℤ)
  have : Algebra.Etale Coeff (cyclotomicTateCoefficients N) :=
    Polynomial.etale_adjoinRoot_cyclotomic hunit
  exact tateCanonicalFormalRing_isIntegralClosure_of_etale_coefficients N _ hN

#print axioms tateCoefficientDiskMap_comp
#print axioms tateCanonicalFormalCoefficientMap_isPullback
#print axioms tateCanonicalFormalRing_isIntegralClosure_of_etale_coefficients
#print axioms tateCanonicalFormalRing_isIntegralClosure_cyclotomic

end
end NajmanSupersingular.YOneModel
