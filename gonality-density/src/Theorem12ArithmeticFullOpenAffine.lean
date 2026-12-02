import Theorem12ArithmeticFullVertical
import Theorem12ArithmeticFullOpenComponents

/-! Affine coordinates and local fields of the arithmetic open family. -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti
open scoped TensorProduct

namespace TheoremTwelve.ArithmeticFull
noncomputable section

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- The canonical affine coordinates respect the arithmetic structure map. -/
theorem affineCoordinates_over [IsAffine X] :
    letI := f.sectionsAlgebra ⊤
    (asIso X.toSpecΓ).inv ≫ f = Spec.algebraMap R Γ(X, ⊤) :=
  by
    have h := f.fromSpec_toSpec (isAffineOpen_top X)
    rw [IsAffineOpen.fromSpec_top] at h
    exact h

theorem arithmeticSections_flat [IsAffine X] [Flat f] :
    letI := f.sectionsAlgebra ⊤
    Module.Flat R Γ(X, ⊤) := by
  let _ := f.sectionsAlgebra ⊤
  have hf : Flat (Spec.algebraMap R Γ(X, ⊤)) := by
    rw [← affineCoordinates_over f]
    infer_instance
  exact RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hf)

/-- Base change of an affine model is the spectrum of the scalar-extended coordinate ring,
with its indicated projection to the coefficient field. -/
theorem exists_affineFibreIso [IsAffine X] (k : Type u) [CommRing k] [Algebra R k] :
    letI := f.sectionsAlgebra ⊤
    ∃ e : pullback f (Spec.algebraMap R k) ≅ Spec (.of (k ⊗[R] Γ(X, ⊤))),
      e.inv ≫ pullback.snd f (Spec.algebraMap R k) = Spec.algebraMap k (k ⊗[R] Γ(X, ⊤)) := by
  let _ := f.sectionsAlgebra ⊤
  let e := asIso X.toSpecΓ
  have he : f = e.hom ≫ Spec.algebraMap R Γ(X, ⊤) := by
    rw [← affineCoordinates_over f, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  obtain ⟨i, _, hi⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct f (Spec.algebraMap R k)
    (CommRingCat.of R) (CommRingCat.of k) Γ(X, ⊤) (Iso.refl _) e (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using he) (by simp)
  exact ⟨i, hi.trans (Category.comp_id _)⟩

section SpecLocal

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (x : PrimeSpectrum A)

set_option backward.isDefEq.respectTransparency false in
/-- Affine stalks and prime localizations agree as algebras over the coefficient ring. -/
def specStalkAlgebraEquiv :
    letI : (Spec (.of A)).Over (Spec (.of k)) := ⟨Spec.algebraMap k A⟩
    (Spec (.of A)).presheaf.stalk x ≃ₐ[k] Localization.AtPrime x.asIdeal := by
  let _ : (Spec (.of A)).Over (Spec (.of k)) := ⟨Spec.algebraMap k A⟩
  let e := Spec.stalkIso (.of A) x
  refine AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) ?_
  intro r
  change e.hom (algebraMap k ((Spec (.of A)).presheaf.stalk x) r) = _
  rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
    ← CommRingCat.comp_apply, Spec.germ_stalkMapIso_hom]
  simp only [Scheme.Modules.baseRingToGlobalSections_apply]
  rw [show (Spec (.of A) ↘ Spec (.of k)) = Spec.algebraMap k A from rfl, Spec.algebraMap]
  let a := CommRingCat.ofHom (algebraMap k A)
  let b := CommRingCat.ofHom (algebraMap A (Localization.AtPrime x.asIdeal))
  have hh : (Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map a).appTop ≫
      (Scheme.ΓSpecIso (.of A)).hom ≫ b =
        CommRingCat.ofHom (algebraMap k (Localization.AtPrime x.asIdeal)) := by
    rw [Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc]
    exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k A _).symm
  exact congrArg (fun h : CommRingCat.of k ⟶ _ ↦ h r) hh

end SpecLocal

#print axioms arithmeticSections_flat
#print axioms exists_affineFibreIso
#print axioms specStalkAlgebraEquiv

end
end TheoremTwelve.ArithmeticFull
