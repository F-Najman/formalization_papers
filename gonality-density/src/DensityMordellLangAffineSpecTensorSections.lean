import DensityMordellLangActualBoxParameterProjection

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Cube

namespace GonalityDensity

universe u

variable {k : Type u} [Field k]
local notation "Base" => Spec (CommRingCat.of k)

noncomputable def affineAlgebraOver (A : CommAlgCat.{u} k) : Over Base :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

set_option backward.isDefEq.respectTransparency false in
/-- Sections on the entire affine scheme recover the chosen algebra, over k. -/
noncomputable def affineAlgebraTopSectionsEquiv (A : CommAlgCat.{u} k) :
    Sec (affineAlgebraOver A).hom ⊤ ≃ₐ[k] A where
  __ := (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
  commutes' := by
    intro a
    let V := (Scheme.ΓSpecIso (CommRingCat.of A))
    let f := Spec.map (CommRingCat.ofHom (algebraMap k A))
    change V.hom (structMap f (⊤ : (Spec (CommRingCat.of A)).Opens) a) = _
    have h : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp) ≫ V.hom =
        CommRingCat.ofHom (algebraMap k A) := by
      rw [show f.appLE ⊤ ⊤ (by simp) = f.appTop from Scheme.Hom.appLE_eq_app _]
      exact (by simp [f,V])
    exact ConcreteCategory.congr_hom h a

/-- An exact affine chart argument can work on the tensor of the normalized
factor algebras or on the actual product affine-box ring of their spectra. -/
theorem exists_affineFactorTensor_sectionEquiv {n : ℕ} (A : Fin n → CommAlgCat.{u} k) :
    let X := fun i ↦ affineAlgebraOver (A i)
    let U : ∀ i, (X i).left.Opens := fun _ ↦ ⊤
    ∃ e : Sec (∏ᶜ X).hom (finProductAffineBox n X U) ≃ₐ[k] finFieldTensor k n A,
      ∀ i a, e (boxFactorCoordinate X U i a) =
        finFieldTensorInclude k n A i (affineAlgebraTopSectionsEquiv (A i) a) := by
  intro X U
  let ρ (i : Fin n) : Sec (X i).hom (U i) ≃ₐ[k] A i := affineAlgebraTopSectionsEquiv (A i)
  have hU (i : Fin n) : IsAffineOpen (U i) := by
    change IsAffineOpen (⊤ : (Spec (CommRingCat.of (A i))).Opens)
    exact isAffineOpen_top _
  obtain ⟨_,f,hf,he⟩ := exists_injective_finProductAffineBox_to_tensor_factorwise n X U hU
    A (fun i ↦ (ρ i).toAlgHom) (fun i ↦ (ρ i).injective)
  have hs : f.range = ⊤ := eq_top_of_finFieldTensorInclude_mem n A f.range (fun i a ↦ by
    obtain ⟨b,rfl⟩ := (ρ i).surjective a
    exact ⟨_,he i b⟩)
  have hfs : Function.Surjective f := by
    intro x
    have hh : x ∈ f.range := by rw [hs]; trivial
    exact hh
  exact ⟨AlgEquiv.ofBijective f ⟨hf,hfs⟩,he⟩

end GonalityDensity

#print axioms GonalityDensity.affineAlgebraTopSectionsEquiv
#print axioms GonalityDensity.exists_affineFactorTensor_sectionEquiv
