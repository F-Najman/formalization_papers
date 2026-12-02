import Theorem13bCuspFormalModel
import Theorem13bCuspInfinityNormal
import Theorem13bCuspCompletionClosure
import TateInfinityCompletion

/-! The completed arithmetic full Tate chart is the integral closure of the formal disk
in its puncture. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Polynomial SectionFive.GoodPrime
open NajmanSupersingular.YOneModel
open scoped PowerSeries TensorProduct

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)
variable (C : Type) [CommRing C] [Algebra (DVR p) C]

local notation "R" => DVR p
local notation "A" => C⟦X⟧
local notation "P" => R[X]
local notation "P₁" => C[X]
local notation "B" => ArithmeticFullInfinityRing N p hg hl
local notation "B₁" => ArithmeticFullInfinityRingBaseChange N p hg hl C
local notation "I" => Ideal.span (Set.singleton (Polynomial.X : P₁))
local notation "C₀" => AdicCompletion I P₁
local notation "T" => C₀ ⊗[P₁] B₁
local notation "t" => (Algebra.TensorProduct.includeLeftRingHom : C₀ →+* T)
  (algebraMap P₁ C₀ Polynomial.X)
local notation "Full" => arithmeticFullTateFormal N p hg hl C
local notation "B₀" => ArithmeticFullTateFormalRing N p hg hl C
local notation "q" => arithmeticFullTateFormalParameter N p hg hl C
local notation "Q" => Localization.Away q
local notation "f" => arithmeticFullTateFormalStructure N p hg hl C
local notation "j" => arithmeticTateFormalJ p C

attribute [local instance] arithmeticFullTateFormalBaseAlgebra
attribute [local instance] arithmeticFullTateFormalPunctureAlgebra

local instance : Algebra P₁ A :=
  ((tateReciprocalJCoordinate C).substAlgEquiv.toRingHom.comp
    Polynomial.coeToPowerSeries.ringHom).toAlgebra
local instance : Algebra P A := (arithmeticTateReciprocalJ p C).toAlgebra
local instance : Algebra P P₁ := Polynomial.algebra R C
local instance : Algebra P₁ B₁ := Algebra.TensorProduct.leftAlgebra
local instance : IsScalarTower P P₁ A := IsScalarTower.of_algebraMap_eq' rfl

private theorem completionTate_comp :
    (infinityChartCompletionTateEquiv C).toRingHom.comp (algebraMap P₁ C₀) =
      algebraMap P₁ A := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro x
    change infinityChartCompletionTateEquiv C (AdicCompletion.of I P₁ (Polynomial.C x)) =
      ((tateReciprocalJCoordinate C).substAlgEquiv.toRingHom.comp
        Polynomial.coeToPowerSeries.ringHom) (Polynomial.C x)
    rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    unfold infinityChartCompletionTateEquiv
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply]
    apply congrArg (fun y : C⟦X⟧ ↦ (tateReciprocalJCoordinate C).substAlgEquiv y)
    let E := MvPowerSeries.toAdicCompletionAlgEquiv Unit C
    apply E.injective
    change E (E.symm _) = E (PowerSeries.C x)
    rw [AlgEquiv.apply_symm_apply]
    have hC : E (PowerSeries.C x) = AdicCompletion.of
        (MvPolynomial.idealOfVars Unit C) (MvPolynomial Unit C) (MvPolynomial.C x) := by
      change MvPowerSeries.toAdicCompletion Unit C (MvPowerSeries.C x) = _
      rw [← MvPolynomial.coe_C, MvPowerSeries.toAdicCompletion_coe]
    rw [hC]
    let E' := (MvPolynomial.uniqueAlgEquiv C Unit).symm
    have hX : E' Polynomial.X = MvPolynomial.X () := by
      change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ()) Polynomial.X = _
      exact Polynomial.eval₂_X _ _
    have hI : Ideal.map E' I = MvPolynomial.idealOfVars Unit C := by
      change Ideal.map E' (Ideal.span ({Polynomial.X} : Set P₁)) =
        MvPolynomial.idealOfVars Unit C
      rw [Ideal.map_span, Set.image_singleton, hX]
      congr 1
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_range]
      exact ⟨fun h ↦ ⟨(), h.symm⟩, fun ⟨i, hi⟩ ↦ by cases i; exact hi.symm⟩
    have hc : E' (Polynomial.C x) = MvPolynomial.C x := E'.commutes x
    exact (AdicCompletion.congrₐ_of E' hI (Polynomial.C x)).trans
      (congrArg (AdicCompletion.of _ _) hc)
  · change infinityChartCompletionTateEquiv C (AdicCompletion.of I P₁ Polynomial.X) =
      ((tateReciprocalJCoordinate C).substAlgEquiv.toRingHom.comp
        Polynomial.coeToPowerSeries.ringHom) Polynomial.X
    rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    exact (infinityChartCompletionTateEquiv_coordinate C).trans
      (tateReciprocalJCoordinate_subst_X C).symm

private def completionTateAlgEquiv : C₀ ≃ₐ[P₁] A where
  __ := infinityChartCompletionTateEquiv C
  commutes' x := RingHom.congr_fun (completionTate_comp C) x

private theorem arithmeticFullTateFormalRing_equiv_tensor :
    ∃ e : B₀ ≃+* (A ⊗[P] B), e q = algebraMap A (A ⊗[P] B) PowerSeries.X := by
  let X := arithmeticFullInfinity N p hg hl
  let b := arithmeticFullInfinityStructure N p hg hl
  let z := (fullProjectiveJ N p hg hl).fromNormalization
  let i := projectiveLine.polynomialChartι R 1
  let r : Spec (.of A) ⟶ Spec (.of P) := Spec.algebraMap P A
  have : IsFinite z := compactFull_finite N p hg hl
  have : IsFinite b := inferInstanceAs (IsFinite (pullback.snd z i))
  have : IsAffine X := isAffine_of_isAffineHom b
  have hb : b = X.isoSpec.hom ≫ Spec.algebraMap P B := by
    change b = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap P B))
    have h : CommRingCat.ofHom (algebraMap P B) = (Scheme.ΓSpecIso (.of P)).inv ≫ b.appTop := rfl
    rw [Scheme.isoSpec_hom, h, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have H := (IsPullback.of_hasPullback b r).paste_horiz (IsPullback.of_hasPullback z i)
  change IsPullback _ _ z j at H
  obtain ⟨e, _, he⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct b r
    (.of P) (.of A) (.of B) (Iso.refl _) X.isoSpec (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using hb) (by simp [r, Spec.algebraMap])
  let E : Full ≅ Spec (.of (A ⊗[P] B)) := H.isoPullback.symm ≪≫ e
  have hE : E.inv ≫ f = Spec.algebraMap A (A ⊗[P] B) := by
    change (e.inv ≫ H.isoPullback.hom) ≫ pullback.snd z j = _
    rw [Category.assoc, H.isoPullback_hom_snd, he, Iso.refl_inv, Category.comp_id]
    rfl
  let F := Scheme.Γ.mapIso E.symm.op ≪≫ Scheme.ΓSpecIso _
  refine ⟨F.commRingCatIsoToRingEquiv, ?_⟩
  have hF : (f).appTop ≫ E.inv.appTop ≫ (Scheme.ΓSpecIso _).hom =
      (Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom (algebraMap A (A ⊗[P] B)) := by
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hE, Scheme.ΓSpecIso_naturality]
  change ((f).appTop ≫ E.inv.appTop ≫ (Scheme.ΓSpecIso _).hom)
    ((Scheme.ΓSpecIso (.of A)).inv PowerSeries.X) = _
  rw [hF, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  rfl

private theorem arithmeticFullTateFormalRing_equiv_completion :
    ∃ e : T ≃+* B₀, ∃ u : B₀ˣ, e t = q * (u : B₀) := by
  obtain ⟨e, he⟩ := arithmeticFullTateFormalRing_equiv_tensor N p hg hl C
  let e₁ := Algebra.TensorProduct.congr (completionTateAlgEquiv C)
    (AlgEquiv.refl : B₁ ≃ₐ[P₁] B₁)
  let e₂ := Algebra.TensorProduct.cancelBaseChange P P₁ A A B
  let E : T ≃+* B₀ := e₁.toRingEquiv.trans (e₂.toRingEquiv.trans e.symm)
  obtain ⟨u, hu⟩ := (tateReciprocalJCoordinate C).exists_unit_toPowerSeries_eq_X_mul
  let g : A →+* A ⊗[P] B := Algebra.TensorProduct.includeLeftRingHom
  let v := Units.map (e.symm.toRingHom.comp g).toMonoidHom u
  refine ⟨E, v, ?_⟩
  apply e.injective
  change e (e.symm (e₂ (e₁ ((algebraMap P₁ C₀ Polynomial.X) ⊗ₜ[P₁] (1 : B₁))))) = _
  rw [RingEquiv.apply_symm_apply, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change e₂ ((completionTateAlgEquiv C) (AdicCompletion.of I P₁ Polynomial.X) ⊗ₜ[P₁] (1 : B₁)) = _
  change e₂ ((infinityChartCompletionTateEquiv C)
    (AdicCompletion.of I P₁ Polynomial.X) ⊗ₜ[P₁] (1 : B₁)) = _
  have hcoord : infinityChartCompletionTateEquiv C (AdicCompletion.of I P₁ Polynomial.X) =
      (tateReciprocalJCoordinate C).toPowerSeries := infinityChartCompletionTateEquiv_coordinate C
  rw [hcoord]
  change e₂ ((tateReciprocalJCoordinate C).toPowerSeries ⊗ₜ[P₁] (1 : B₁)) = _
  rw [show (1 : B₁) = (1 : P₁) ⊗ₜ[P] (1 : B) from
    (Algebra.TensorProduct.one_def).symm, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  rw [hu, map_mul, he]
  change g (PowerSeries.X * (u : A)) = g PowerSeries.X * e (e.symm (g (u : A)))
  rw [map_mul, RingEquiv.apply_symm_apply]

/-- Over ind-étale Noetherian coefficients, the actual arithmetic full-level formal Tate
chart is the integral closure of the formal disk in the chart's localization at q. -/
theorem arithmeticFullTateFormalRing_isIntegralClosure
    [IsNoetherianRing C] [Algebra.IndEtale R C] : IsIntegralClosure B₀ A Q := by
  have : Module.Finite P₁ B₁ := arithmeticFullInfinityBaseChange_finite N p hg hl C
  have : IsIntegrallyClosedIn B₁ (Localization.Away (algebraMap P₁ B₁ Polynomial.X)) :=
    arithmeticFullInfinityBaseChange_isIntegrallyClosedIn_away N p hg hl C
  have : IsIntegrallyClosedIn T (Localization.Away t) :=
    finiteCompletionTensor_isIntegrallyClosedIn_away Polynomial.X
      (arithmeticFullInfinityBaseChange_parameter N p hg hl C)
  obtain ⟨e, u, hu⟩ := arithmeticFullTateFormalRing_equiv_completion N p hg hl C
  have h := isIntegrallyClosedIn_away_of_unit_coordinate e t q u hu
  have : IsFinite f := arithmeticFullTateFormalStructure_finite N p hg hl C
  have : IsAffine Full := isAffine_of_isAffineHom f
  have : Module.Finite A B₀ := (f).moduleFinite_appTop rfl
  obtain ⟨hi, hclosed⟩ := isIntegrallyClosedIn_iff.mp h
  have hcomp : algebraMap A Q = (algebraMap B₀ Q).comp (algebraMap A B₀) := rfl
  refine ⟨hi, fun {z} ↦ ⟨?_, ?_⟩⟩
  · intro hz
    change (algebraMap A Q).IsIntegralElem z at hz
    rw [hcomp] at hz
    exact hclosed (RingHom.IsIntegralElem.of_comp hz)
  · rintro ⟨b, rfl⟩
    have hB : (algebraMap A B₀).IsIntegralElem b := IsIntegral.of_finite («R» := A) b
    change (algebraMap A Q).IsIntegralElem _
    rw [hcomp]
    exact RingHom.IsIntegralElem.map hB _

#print axioms arithmeticFullTateFormalRing_isIntegralClosure

end
end Theorem13
