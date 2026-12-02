import DensityProjectiveGrassmannian
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-! # Affine points over a fixed affine base -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R]
variable {X Y : Over (Spec (.of R))}

/-- The points of a scheme over `Spec R` valued in a commutative `R`-algebra. -/
abbrev AffineOverPoint (X : Over (Spec (.of R))) (A : Type u) [CommRing A] [Algebra R A] :=
  {a : Spec (.of A) ⟶ X.left // a ≫ X.hom = Spec.algebraMap R A}

namespace AffineOverPoint

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Precomposing with the spectrum of an algebra map changes the coefficients of a point. -/
def map (f : A →ₐ[R] B) (a : AffineOverPoint X A) : AffineOverPoint X B :=
  ⟨Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ a.val, by
    rw [Category.assoc, a.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun r : R →+* B ↦ Spec.map (CommRingCat.ofHom r))
    exact RingHom.ext f.commutes⟩

@[simp]
theorem map_val (f : A →ₐ[R] B) (a : AffineOverPoint X A) :
    (map f a).val = Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ a.val := rfl

end AffineOverPoint

variable (F : ∀ (A : Type u) [CommRing A] [Algebra R A],
    AffineOverPoint X A → AffineOverPoint Y A)

private def affineOverPointFunctorValue {A : CommRingCat.{u}} (a : Spec A ⟶ X.left) :
    Spec A ⟶ Y.left :=
  letI : Algebra R A := (Spec.preimage (a ≫ X.hom)).hom.toAlgebra
  (F A ⟨a, by rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom,
    Spec.map_preimage]⟩).val

private theorem affineOverPointFunctorValue_eq {A : Type u} [CommRing A] [Algebra R A]
    (a : AffineOverPoint X A) :
    affineOverPointFunctorValue F a.val = (F A a).val := by
  have hφ : (Spec.preimage (a.val ≫ X.hom)).hom = algebraMap R A := by
    rw [a.property, Spec.algebraMap, Spec.preimage_map, CommRingCat.hom_ofHom]
  have hA : (Spec.preimage (a.val ≫ X.hom)).hom.toAlgebra = ‹Algebra R A› := by
    rw [hφ, toAlgebra_algebraMap]
  unfold affineOverPointFunctorValue
  generalize_proofs
  revert ‹_ = _›
  rw [hA]
  intro _
  rfl

variable (hF : ∀ (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (a : AffineOverPoint X A), F B (a.map f) = (F A a).map f)

include hF in
private theorem affineOverPointFunctorValue_comp {A B : CommRingCat.{u}}
    (φ : Spec B ⟶ Spec A) (a : Spec A ⟶ X.left) :
    affineOverPointFunctorValue F (φ ≫ a) = φ ≫ affineOverPointFunctorValue F a := by
  obtain ⟨r, hr⟩ := Spec.map_surjective (a ≫ X.hom)
  obtain ⟨f, rfl⟩ := Spec.map_surjective φ
  let : Algebra R A := r.hom.toAlgebra
  let : Algebra R B := (f.hom.comp r.hom).toAlgebra
  let f' : A →ₐ[R] B := { f.hom with commutes' := fun _ ↦ rfl }
  let a' : AffineOverPoint X A := ⟨a, by
    rw [← hr, Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]⟩
  have hf' : CommRingCat.ofHom (f' : A →+* B) = f := CommRingCat.ofHom_hom f
  rw [← hf']
  change affineOverPointFunctorValue F (a'.map f').val =
    Spec.map (CommRingCat.ofHom (f' : A →+* B)) ≫ affineOverPointFunctorValue F a'.val
  rw [affineOverPointFunctorValue_eq, affineOverPointFunctorValue_eq, hF, AffineOverPoint.map_val]

/-- Natural transformations on the affine points over an affine base give morphisms of schemes
over that base. -/
def overHomOfAffinePoints : X ⟶ Y :=
  let j := Scheme.homOfAffinePoints (affineOverPointFunctorValue F)
    (affineOverPointFunctorValue_comp F hF)
  Over.homMk j <| by
    apply Scheme.hom_ext_of_forall_spec
    intro A a
    let : Algebra R A := (Spec.preimage (a ≫ X.hom)).hom.toAlgebra
    let a' : AffineOverPoint X A := ⟨a, by
      rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom,
        Spec.map_preimage]⟩
    change a'.val ≫ j ≫ Y.hom = a'.val ≫ X.hom
    rw [← Category.assoc, Scheme.comp_homOfAffinePoints,
      affineOverPointFunctorValue_eq, (F A a').property, a'.property]

/-- The induced morphism evaluates to the original transformation at every affine point. -/
theorem affineOverPoint_comp_overHomOfAffinePoints
    {A : Type u} [CommRing A] [Algebra R A] (a : AffineOverPoint X A) :
    a.val ≫ (overHomOfAffinePoints F hF).left = (F A a).val :=
  (Scheme.comp_homOfAffinePoints (affineOverPointFunctorValue F)
    (affineOverPointFunctorValue_comp F hF) a.val).trans (affineOverPointFunctorValue_eq F a)

/-- If a natural transformation is injective on all standard affine tests,
the underlying morphism is a monomorphism. -/
theorem mono_left_overHomOfAffinePoints
    (hInj : ∀ (A : Type u) [CommRing A] [Algebra R A], Function.Injective (F A)) :
    Mono (overHomOfAffinePoints F hF).left := by
  refine ⟨fun {Z} g h heq ↦ ?_⟩
  apply Scheme.hom_ext_of_forall_spec
  intro A c
  let p := c ≫ g
  let q := c ≫ h
  have hEq : p ≫ (overHomOfAffinePoints F hF).left =
      q ≫ (overHomOfAffinePoints F hF).left := by
    simpa only [p, q, Category.assoc] using congrArg (c ≫ ·) heq
  have hBase : p ≫ X.hom = q ≫ X.hom := by
    rw [← Over.w (overHomOfAffinePoints F hF), ← Category.assoc, ← Category.assoc, hEq]
  let : Algebra R A := (Spec.preimage (p ≫ X.hom)).hom.toAlgebra
  let p' : AffineOverPoint X A := ⟨p, by
    rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom,
      Spec.map_preimage]⟩
  let q' : AffineOverPoint X A := ⟨q, hBase.symm.trans p'.property⟩
  have hP : F A p' = F A q' := Subtype.ext (by
    rw [← affineOverPoint_comp_overHomOfAffinePoints F hF p',
      ← affineOverPoint_comp_overHomOfAffinePoints F hF q']
    exact hEq)
  exact congrArg Subtype.val (hInj A hP)

#print axioms overHomOfAffinePoints
#print axioms affineOverPoint_comp_overHomOfAffinePoints
#print axioms mono_left_overHomOfAffinePoints

end
end GonalityDensity
