import TateCanonicalFormalDisk
import ModularCuspStrictHenselNormal
import TateInfinityCompletion
import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-!
# Affine coordinates on the canonical arithmetic formal disk

The canonical model over the full Tate disk is the actual finite affine
infinity chart tensored with the base formal disk. The coordinates track both
the reciprocal-j polynomial and the Tate parameter.
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

/-- The polynomial algebra defined by the arithmetic reciprocal-j series. -/
abbrev tateReciprocalJPolynomialAlgebra : Algebra (infinityPolynomialRing N) R⟦X⟧ :=
  (tateReciprocalJRingMap N R).toAlgebra

attribute [local instance] tateReciprocalJPolynomialAlgebra

/-- Affine coordinates on the canonical arithmetic formal model, with the parameter retained
as the image of the parameter of the base disk. -/
theorem tateCanonicalFormalRing_equiv_infinityTensor (hN : 4 ≤ N) :
    ∃ e : TateCanonicalFormalRing N R ≃+*
        (R⟦X⟧ ⊗[infinityPolynomialRing N] modularInfinityChartRing N),
      e (tateCanonicalFormalParameter N R) =
        Algebra.TensorProduct.includeLeftRingHom (PowerSeries.X : R⟦X⟧) := by
  let A := CommRingCat.of (infinityPolynomialRing N)
  let C := CommRingCat.of R⟦X⟧
  let X := modularInfinityChart N
  let p := modularInfinityChartStructure N
  let f := modularNormalizationToJLine N
  let j := projectiveLine.polynomialChartι (PrimeToLevelRing N) 1
  let g := tateFormalJMap N R
  let r : Spec C ⟶ Spec A := Spec.map (CommRingCat.ofHom (tateReciprocalJRingMap N R))
  have : IsFinite f := modularNormalizationToJLine_isFinite N hN
  have : IsFinite p := inferInstanceAs (IsFinite (pullback.snd f j))
  have : IsAffine X := isAffine_of_isAffineHom p
  let B := CommRingCat.of (modularInfinityChartRing N)
  have hp : p = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    have halg : CommRingCat.ofHom (algebraMap A B) = (Scheme.ΓSpecIso A).inv ≫ p.appTop := by
      apply CommRingCat.hom_ext
      rw [CommRingCat.hom_ofHom, Scheme.Hom.algebraMap_sections]
      exact congrArg (fun a : Γ(Spec A, ⊤) ⟶ B ↦ ((Scheme.ΓSpecIso A).inv ≫ a).hom)
        (p.app_eq_appLE (U := ⊤)).symm
    rw [Scheme.isoSpec_hom, halg, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  obtain ⟨i, _, hsnd⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct p r A C B
    (Iso.refl _) X.isoSpec (Iso.refl _) (by simpa only [Iso.refl_hom, Category.comp_id] using hp)
    (by change r ≫ 𝟙 _ = 𝟙 _ ≫ r; simp)
  have h := (IsPullback.of_hasPullback p r).paste_horiz (IsPullback.of_hasPullback f j)
  change IsPullback _ _ _ g at h
  let E : tateCanonicalFormalModel N R ≅ Spec (.of (C ⊗[A] B)) := h.isoPullback.symm ≪≫ i
  have hE : E.inv ≫ tateCanonicalFormalStructure N R =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : C →+* C ⊗[A] B)) := by
    change (i.inv ≫ h.isoPullback.hom) ≫ pullback.snd f g = _
    rw [Category.assoc, h.isoPullback_hom_snd, hsnd, Iso.refl_inv, Category.comp_id]
  let e := Scheme.Γ.mapIso E.symm.op ≪≫ Scheme.ΓSpecIso _
  refine ⟨e.commRingCatIsoToRingEquiv, ?_⟩
  change (Scheme.ΓSpecIso _).hom
    (E.inv.appTop ((tateCanonicalFormalStructure N R).appTop
      ((Scheme.ΓSpecIso C).inv PowerSeries.X))) = _
  have hT : (tateCanonicalFormalStructure N R).appTop ≫ E.inv.appTop ≫
      (Scheme.ΓSpecIso _).hom =
      (Scheme.ΓSpecIso C).hom ≫ CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : C →+* C ⊗[A] B) := by
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hE, Scheme.ΓSpecIso_naturality]
  change ((tateCanonicalFormalStructure N R).appTop ≫ E.inv.appTop ≫ (Scheme.ΓSpecIso _).hom)
    ((Scheme.ΓSpecIso C).inv PowerSeries.X) = _
  rw [hT, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  rfl

#print axioms tateCanonicalFormalRing_equiv_infinityTensor

end
end NajmanSupersingular.YOneModel
