import DensityMordellLangIntegralProducts
import DensityMordellLangFiniteTensorFractionDomain
import DensityMordellLangFaithfulNormalizationChart

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Cube
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

/-- On an affine scheme over a field the top section algebra identifies with
the given coordinate algebra over that same field. -/
noncomputable def specTopSectionAlgEquiv
    {k R : Type u} [Field k] [CommRing R] [Algebra k R] :
    R ≃ₐ[k] Sec (Spec.algebraMap k R) ⊤ where
  __ := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  commutes' a := by
    change (Scheme.ΓSpecIso (CommRingCat.of R)).inv (algebraMap k R a) =
      structMap (Spec.algebraMap k R) ⊤ a
    change ((CommRingCat.ofHom (algebraMap k R)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv) a =
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (Spec.map (CommRingCat.ofHom (algebraMap k R))).appTop) a
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))) a

/-- The tensor of the actual affine algebras of finitely many geometrically
integral finite-type schemes over a field is a domain. -/
theorem isDomain_finFieldTensor_of_geometricallyIntegral_spec
    {k : Type u} [Field k] (n : ℕ) (A : Fin n → CommAlgCat.{u} k)
    (hG : ∀ i, GeometricallyIntegral (Spec.algebraMap k (A i)))
    (hF : ∀ i, LocallyOfFiniteType (Spec.algebraMap k (A i))) :
    IsDomain (finFieldTensor k n A) := by
  let X i := Over.mk (Spec.algebraMap k (A i))
  have h : GeometricallyIntegral (∏ᶜ X).hom :=
    geometricallyIntegral_finite_product_of_field X hG (fun i => by
      letI : LocallyOfFiniteType (X i).hom := hF i
      exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance)
  letI : GeometricallyIntegral (∏ᶜ X).hom := h
  letI : IsIntegral (∏ᶜ X).left := GeometricallyIntegral.isIntegral_of_subsingleton (∏ᶜ X).hom
  let U (i : Fin n) : (X i).left.Opens := ⊤
  have hU (i : Fin n) : IsAffineOpen (U i) := isAffineOpen_top (Spec (CommRingCat.of (A i)))
  have topBox (m : ℕ) (Y : Fin m → Over (Spec (CommRingCat.of k))) :
      finProductAffineBox m Y (fun _ => ⊤) = ⊤ := by
    induction m with
    | zero => rfl
    | succ m ih => rw [finProductAffineBox, ih]; simp [box]
  have hTop : finProductAffineBox n X U = ⊤ := topBox n X
  letI : Nonempty (finProductAffineBox n X U) := hTop ▸ inferInstanceAs (Nonempty (⊤ : (∏ᶜ X).left.Opens))
  obtain ⟨e⟩ := exists_finProductAffineBox_to_chartTensor_equiv n X U hU
  let B i := CommAlgCat.of k (Sec (X i).hom (U i))
  have hDom : IsDomain (Sec (∏ᶜ X).hom (finProductAffineBox n X U)) :=
    IsIntegral.component_integral _
  letI : IsDomain (finFieldTensor k n B) := e.symm.toMulEquiv.isDomain
  exact isDomain_finFieldTensor_of_factor_embeddings n A B
    (fun _ => specTopSectionAlgEquiv.toAlgHom) (fun _ => specTopSectionAlgEquiv.injective)

#print axioms isDomain_finFieldTensor_of_geometricallyIntegral_spec

end GonalityDensity
