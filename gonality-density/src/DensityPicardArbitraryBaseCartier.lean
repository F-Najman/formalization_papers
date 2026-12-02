import DensityPicardEvaluationIdeal
import TauCeti.RingTheory.Smooth.Fiber.Regular
import TauCeti.RingTheory.Flat.QuotientRegular

/-!
# Fibrewise regular principal quotients over arbitrary smooth bases

A function on a smooth algebra that is regular on every residue fibre
cuts out a flat quotient over the base, with no Noetherian restriction.
-/

open TensorProduct Algebra.TensorProduct
open CategoryTheory AlgebraicGeometry MonoidalCategory
open Scheme Scheme.IdealSheafData Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace GonalityDensity

universe u

section Ring

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise regularity survives arbitrary commutative scalar extension. -/
theorem isSMulRegular_fibre_of_baseChange
    (b : B) (h : ∀ (p : Ideal A) [p.IsPrime], IsSMulRegular (p.Fiber B)
      ((1 : p.ResidueField) ⊗ₜ[A] b))
    (S : Type u) [CommRing S] [Algebra A S] (q : Ideal S) [q.IsPrime] :
    IsSMulRegular (q.Fiber (S ⊗[A] B)) ((1 : q.ResidueField) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] b)) := by
  let p := q.comap (algebraMap A S)
  have : p.IsPrime := Ideal.IsPrime.comap (algebraMap A S)
  let i : p.ResidueField →ₐ[A] q.ResidueField :=
    Ideal.ResidueField.mapₐ p q (Algebra.ofId A S) rfl
  let : Algebra p.ResidueField q.ResidueField := i.toRingHom.toAlgebra
  have : Module.Free p.ResidueField q.ResidueField := Module.Free.of_divisionRing _ _
  have : Module.Flat p.ResidueField q.ResidueField := Module.Flat.of_free
  have : IsScalarTower A p.ResidueField q.ResidueField :=
    .of_algebraMap_eq fun a ↦ (i.commutes a).symm
  let t : p.Fiber B := (1 : p.ResidueField) ⊗ₜ[A] b
  have hreg : IsSMulRegular (q.ResidueField ⊗[p.ResidueField] p.Fiber B)
      ((1 : q.ResidueField) ⊗ₜ[p.ResidueField] t) := by
    simpa only [IsSMulRegular, smul_eq_mul, ← LinearMap.mulLeft_apply (R := p.ResidueField),
      LinearMap.mulLeft_tmul, LinearMap.mulLeft_one, ← LinearMap.lTensor_def] using
      (Module.Flat.lTensor_preserves_injective_linearMap (M := q.ResidueField)
        (LinearMap.mulLeft p.ResidueField t) (h p))
  let e := (cancelBaseChange A p.ResidueField q.ResidueField q.ResidueField B).trans
    (cancelBaseChange A S q.ResidueField q.ResidueField B).symm
  have he : e ((1 : q.ResidueField) ⊗ₜ[p.ResidueField] t) =
      ((1 : q.ResidueField) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] b)) := by
    simp [e, t]
  rw [← he, TauCeti.isSMulRegular_map_iff]
  exact hreg

/-- A smooth algebra modulo a function regular on every fibre is flat
over the base. -/
theorem flat_principalQuotient_of_smooth_of_fibrewise_regular
    [Algebra.Smooth A B] (b : B) (h : ∀ (p : Ideal A) [p.IsPrime],
      IsSMulRegular (p.Fiber B) ((1 : p.ResidueField) ⊗ₜ[A] b)) :
    Module.Flat A (B ⧸ Ideal.span {b}) := by
  have : Module.Flat A B := inferInstance
  refine Module.Flat.quotient_span_singleton_of_lTensor_mulLeft_injective b ?_
  intro I _
  let S := A ⧸ I
  let x : S ⊗[A] B := (1 : S) ⊗ₜ[A] b
  have hr : IsSMulRegular (S ⊗[A] B) x :=
    Algebra.Smooth.isSMulRegular_of_forall_isSMulRegular_fiber fun q _ ↦
      isSMulRegular_fibre_of_baseChange b h S q
  simpa only [IsSMulRegular, smul_eq_mul, ← LinearMap.mulLeft_apply (R := A),
    LinearMap.mulLeft_tmul, LinearMap.mulLeft_one, ← LinearMap.lTensor_def, x] using hr

end Ring

section Schemes

noncomputable section

variable {X S : Scheme.{u}} {f : X ⟶ S}

set_option backward.isDefEq.respectTransparency false in
/-- On a smooth family a locally principal ideal with effective Cartier
residue fibres is a relative effective Cartier divisor over an arbitrary base. -/
theorem isRelativeEffectiveCartier_of_locallyPrincipal_of_residueFibers_of_smooth
    [Smooth f] (I : X.IdealSheafData)
    (hPrincipal : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X, U), I.ideal U = Ideal.span {a})
    (hFiber : ∀ s : S, (I.comap (f.fiberι s)).IsEffectiveCartier) :
    I.IsRelativeEffectiveCartier f := by
  have : LocallyOfFinitePresentation I.subschemeι :=
    I.locallyOfFinitePresentation_subschemeι_of_locallyPrincipal hPrincipal
  have : Flat (I.subschemeι ≫ f) := by
    apply I.flat_subschemeι_comp_of_forall_exists f
    intro W x hxW
    obtain ⟨U, hUW, hxU, a, hUa⟩ :=
      I.exists_eq_span_singleton_le_of_locallyPrincipal hPrincipal (f ⁻¹ᵁ W.val) hxW
    refine ⟨U, hUW, hxU, ?_⟩
    let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
    change Module.Flat Γ(S, W) (Γ(X, U) ⧸ I.ideal U)
    rw [hUa]
    have : Algebra.Smooth Γ(S, W) Γ(X, U) :=
      HasRingHomProperty.appLE @Smooth f ‹_› W U hUW
    apply flat_principalQuotient_of_smooth_of_fibrewise_regular
    intro P _
    exact isSMulRegular_fiber_of_ideal_eq_span_singleton W.property U hUW rfl P
      (IsEffectiveCartier.comap_fst_of_comap_fiberι _ (hFiber _)) hUa
  exact isRelativeEffectiveCartier_iff_forall_isEffectiveCartier_comap_fiberι_of_smooth.mpr hFiber

/-- A line-bundle morphism to the unit, nonzero on each integral fibre of
a smooth family, cuts out a relative Cartier divisor on any base. -/
theorem isRelativeEffectiveCartier_imageIdealSheaf_of_fibrewise_nonzero_of_smooth
    (f : X ⟶ S) [Smooth f] [∀ s : S, IsIntegral (f.fiber s)]
    (L : InvertibleSheaf X) (φ : L.obj ⟶ 𝟙_ X.Modules)
    (h : ∀ s : S, (Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom ≠ 0) :
    φ.imageIdealSheaf.IsRelativeEffectiveCartier f :=
  isRelativeEffectiveCartier_of_locallyPrincipal_of_residueFibers_of_smooth _
    (imageIdealSheaf_lineBundle_locallyPrincipal L φ)
    (fun s ↦ isEffectiveCartier_comap_imageIdealSheaf_of_nonzero (f.fiberι s) L φ (h s))

end

end Schemes

#print axioms isSMulRegular_fibre_of_baseChange
#print axioms flat_principalQuotient_of_smooth_of_fibrewise_regular
#print axioms isRelativeEffectiveCartier_of_locallyPrincipal_of_residueFibers_of_smooth
#print axioms isRelativeEffectiveCartier_imageIdealSheaf_of_fibrewise_nonzero_of_smooth

end GonalityDensity
