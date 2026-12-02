import IgusaFourNormalRange
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# An affine isomorphism criterion for the level-four conic chart

A dominant morphism from the smooth conic chart to an affine integral
scheme with a normal ring of sections is an isomorphism when the induced
map contains the j-invariant and its generic point does not factor
through a proper intermediate field.
-/

open AlgebraicGeometry CategoryTheory TauCeti WeierstrassCurve

namespace IgusaLevelFour

/-- The conic chart is isomorphic to a normal affine target if the pullback of a global section is
the conic j-invariant and the generic map admits no proper intermediate field of definition. -/
theorem conicOpen_isIso_of_affine_generic
    (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {Y : Scheme} [IsIntegral Y] [IsAffine Y] [IsIntegrallyClosed Γ(Y, ⊤)]
    (q : Y ⟶ Spec (.of K))
    (f : Spec (.of (ConicOpenRing K)) ⟶ Y) [IsDominant f]
    (hf : f ≫ q = Spec.map (CommRingCat.ofHom (algebraMap K (ConicOpenRing K))))
    (hj : (scaledLegendre 1 (conicOpenParameter K)).j ∈
      Set.range ((f.appTop ≫ (Scheme.ΓSpecIso (.of (ConicOpenRing K))).hom).hom))
    (hfield : ∀ (J : IntermediateField K (RatFunc K)) (u : Spec (.of J) ⟶ Y),
      Spec.map (CommRingCat.ofHom J.val.toRingHom) ≫ u =
        Spec.map (CommRingCat.ofHom (conicOpenToRatFunc K)) ≫ f → J = ⊤) :
    IsIso f := by
  let : Algebra K Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop).hom.toAlgebra
  let bMor := f.appTop ≫ (Scheme.ΓSpecIso (.of (ConicOpenRing K))).hom
  have hCoeff :
      (Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop ≫ f.appTop ≫
        (Scheme.ΓSpecIso (.of (ConicOpenRing K))).hom =
          CommRingCat.ofHom (algebraMap K (ConicOpenRing K)) := by
    rw [← Scheme.Hom.comp_appTop_assoc, hf, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  let b : Γ(Y, ⊤) →ₐ[K] ConicOpenRing K :=
    { bMor.hom with
      commutes' := fun k ↦ congrArg (fun m : CommRingCat.of K ⟶ _ ↦ m k) hCoeff }
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have hb : Function.Injective b :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1.comp (f.app_injective ⊤)
  have hSpec : f ≫ Y.isoSpec.hom = Spec.map bMor := by
    rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom,
      ← Spec.map_comp]
  let cMor := CommRingCat.ofHom (conicOpenToRatFunc K)
  have hs : Function.Surjective b := by
    apply conicOpen_surjective_of_normal_of_generic_field K b hb hj
    intro J hJ
    let bJ : Γ(Y, ⊤) →+* J :=
      ((conicOpenToRatFunc K).comp b.toRingHom).codRestrict J.toSubfield.toSubring
        (fun r ↦ hJ ⟨r, rfl⟩)
    let u : Spec (.of J) ⟶ Y := Spec.map (CommRingCat.ofHom bJ) ≫ Y.isoSpec.inv
    apply hfield J u
    rw [← cancel_mono Y.isoSpec.hom]
    simp only [Category.assoc]
    calc
      Spec.map (CommRingCat.ofHom J.val.toRingHom) ≫ u ≫ Y.isoSpec.hom =
          Spec.map (CommRingCat.ofHom bJ ≫ CommRingCat.ofHom J.val.toRingHom) := by
            simp only [u, Category.assoc, Iso.inv_hom_id, Category.comp_id, Spec.map_comp]
      _ = Spec.map (bMor ≫ cMor) := rfl
      _ = Spec.map cMor ≫ f ≫ Y.isoSpec.hom := by rw [Spec.map_comp, hSpec]
  have : IsIso bMor := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hb, hs⟩
  have : IsIso (f ≫ Y.isoSpec.hom) := by rw [hSpec]; infer_instance
  exact IsIso.of_isIso_comp_right f Y.isoSpec.hom

#print axioms conicOpen_isIso_of_affine_generic

end IgusaLevelFour
