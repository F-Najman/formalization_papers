import DensityAffineOverPoints

/-! # Grassmannian coordinates for compatible affine quotients -/

open AlgebraicGeometry CategoryTheory TensorProduct
open TauCeti Module.Grassmannian

namespace GonalityDensity

noncomputable section

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {d : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- A quotient of constant rank commutes with scalar extension once the original kernel
maps to the new kernel. Equality follows from finite projectivity and equal ranks. -/
theorem map_grassmannian_ofSurjective_eq_of_ker
    {A B P Q : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup Q] [Module B Q] [Module.Finite B Q] [Module.Projective B Q]
    (φ : A →ₐ[R] B) (a : (A ⊗[R] M) →ₗ[A] P) (b : (B ⊗[R] M) →ₗ[B] Q)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hPa : ∀ x, Module.rankAtStalk P x = d) (hQb : ∀ x, Module.rankAtStalk Q x = d)
    (hker : ∀ x, a x = 0 → b (φ.toLinearMap.rTensor M x) = 0) :
    map φ (ofSurjective a ha hPa) = ofSurjective b hb hQb := by
  apply eq_of_le
  rw [map_toSubmodule_eq_span, toSubmodule_ofSurjective, toSubmodule_ofSurjective,
    Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact hker x hx

section Geometry

variable (X : Over (Spec (.of R)))

local notation "Grass" => Over.mk (Module.Grassmannian.toSpec R M d)

variable (F : ∀ (A : Type u) [CommRing A] [Algebra R A],
  AffineOverPoint X A → G(d, A ⊗[R] M; A))

private def affineGrassmannianPoint
    (A : Type u) [CommRing A] [Algebra R A] (a : AffineOverPoint X A) :
    AffineOverPoint (Grass) A :=
  ⟨toSchemeHom (F A a), toSchemeHom_toSpec (F A a)⟩

variable (hF : ∀ (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (a : AffineOverPoint X A), F B (a.map φ) = map φ (F A a))

include hF in
private theorem affineGrassmannianPoint_map
    (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (a : AffineOverPoint X A) :
    affineGrassmannianPoint X F B (a.map φ) = (affineGrassmannianPoint X F A a).map φ := by
  apply Subtype.ext
  change toSchemeHom (F B (a.map φ)) =
    Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ toSchemeHom (F A a)
  rw [hF, toSchemeHom_map]

/-- Compatible rank quotients of the sections on all affine tests define a scheme morphism
to the Grassmannian. -/
def grassmannianMorphismOfAffineQuotients : X ⟶ Grass :=
  overHomOfAffinePoints (affineGrassmannianPoint X F) (affineGrassmannianPoint_map X F hF)

/-- The Grassmannian map pulls back to the given quotient on each affine point. -/
theorem grassmannianMorphismOfAffineQuotients_affine_point
    {A : Type u} [CommRing A] [Algebra R A] (a : AffineOverPoint X A) :
    a.val ≫ (grassmannianMorphismOfAffineQuotients X F hF).left = toSchemeHom (F A a) :=
  affineOverPoint_comp_overHomOfAffinePoints _ _ a

include hF in
/-- A proper scheme over a field is projective if the affine section quotients determine
its points. -/
theorem isProjectiveOver_of_injective_affine_rank_quotients (hField : IsField R)
    [Module.Finite R M] [IsProper X.hom]
    (hInj : ∀ (A : Type u) [CommRing A] [Algebra R A], Function.Injective (F A)) :
    letI : X.left.Over (Spec (.of R)) := ⟨X.hom⟩
    X.left.IsProjectiveOver R := by
  let : Field R := hField.toField
  let : X.left.Over (Spec (.of R)) := ⟨X.hom⟩
  let j := grassmannianMorphismOfAffineQuotients X F hF
  have hMono : Mono j.left := mono_left_overHomOfAffinePoints _ _ fun A _ _ a b hab ↦
    hInj A (toSchemeHom_injective (congrArg Subtype.val hab))
  have hProper : IsProper (X.left ↘ Spec (.of R)) := inferInstanceAs (IsProper X.hom)
  have hOver : j.left.IsOver (Spec (.of R)) := ⟨Over.w j⟩
  exact isProjectiveOver_of_mono_to_sectionGrassmannian R M d j.left

end Geometry

#print axioms map_grassmannian_ofSurjective_eq_of_ker
#print axioms grassmannianMorphismOfAffineQuotients
#print axioms isProjectiveOver_of_injective_affine_rank_quotients

end
end GonalityDensity
