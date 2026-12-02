import DensityCommonSliceGeometry
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Products
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.CohenMacaulay

/-!
# Projective products for curve sections

The product and scalar-twisted product of supplied projective curve sections
are projective over the same field.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A projective scheme over an affine base has a closed immersion into a
polynomial projective space with finitely many coordinates. -/
theorem exists_polynomialProjectiveEmbedding {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ (σ : Type u) (_ : Finite σ)
      (f : Over.mk (X ↘ Spec (.of R)) ⟶
        Over.mk (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R))),
      IsClosedImmersion f.left := by
  obtain ⟨n, i, hi, hio⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi R (X := X)
  let σ := ULift.{u} (Fin (n + 2))
  let M := Fin (n + 2) → R
  let b : Module.Basis σ R M := (Pi.basisFun R (Fin (n + 2))).reindex Equiv.ulift.symm
  let e := SymmetricAlgebra.equivMvPolynomial b
  let f : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M →+*ᵍ
        MvPolynomial.homogeneousSubmodule σ R :=
    ⟨e.toRingHom, fun {n a} ha ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b n a).mpr ha)⟩
  let g : MvPolynomial.homogeneousSubmodule σ R →+*ᵍ
        TauCeti.SymmetricAlgebra.homogeneousSubmodule R M :=
    ⟨e.symm.toRingHom, fun {n a} ha ↦
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b n (e.symm a)).mp
        (by simpa only [e, AlgEquiv.apply_symm_apply] using
          (MvPolynomial.mem_homogeneousSubmodule _ _).mp ha)⟩
  let E := Proj.mapIso f g e.apply_symm_apply e.symm_apply_apply
  have hE : E.inv ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R) =
      TauCeti.SymmetricAlgebra.projToSpec R M := by
    rw [← Proj.toSpecCoeff_homogeneousSubmodule]
    change Proj.map g _ ≫ _ = _
    apply Proj.map_toSpecCoeff
    intro r
    apply Subtype.ext
    exact e.symm.commutes r
  refine ⟨σ, inferInstance, Over.homMk (i ≫ E.inv) ?_, ?_⟩
  · simp only [Category.assoc, hE, Over.mk_hom]
    exact comp_over i (Spec (.of R))
  · change IsClosedImmersion (i ≫ E.inv)
    infer_instance

/-- Projectivity of an actual product over an affine base, via the Segre immersion. -/
theorem isProjectiveOver_product {R : Type u} [CommRing R]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [X.IsProjectiveOver R] [Y.IsProjectiveOver R] :
    let c := X ↘ Spec (.of R)
    let b := Y ↘ Spec (.of R)
    letI : (pullback c b).Over (Spec (.of R)) := ⟨pullback.fst c b ≫ c⟩
    (pullback c b).IsProjectiveOver R := by
  let c := X ↘ Spec (.of R)
  let b := Y ↘ Spec (.of R)
  let : (pullback c b).Over (Spec (.of R)) := ⟨pullback.fst c b ≫ c⟩
  let C := Over.mk c
  let B := Over.mk b
  obtain ⟨σ, hσ, f, hf⟩ := exists_polynomialProjectiveEmbedding (R := R) (X := X)
  obtain ⟨τ, hτ, g, hg⟩ := exists_polynomialProjectiveEmbedding (R := R) (X := Y)
  let P := Over.mk (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R))
  let Q := Over.mk (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule τ R))
  let m : pullback c b ⟶ pullback P.hom Q.hom :=
    (Over.prodLeftIsoPullback C B).inv ≫ (prod.map f g).left ≫
      (Over.prodLeftIsoPullback P Q).hom
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have hm : IsClosedImmersion (prod.map f g).left :=
    MorphismProperty.prod_map_left (P := @IsClosedImmersion) f g hf hg
  have : IsClosedImmersion m := by
    dsimp only [m]
    infer_instance
  let t := m ≫ Proj.segre (σ := σ) (τ := τ) R
  have ht : t.IsOver (Spec (.of R)) := ⟨by
    change t ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (σ × τ) R) =
      pullback.fst c b ≫ c
    simp only [t, m, Category.assoc, Proj.segre_toSpecCoeff]
    change (Over.prodLeftIsoPullback C B).inv ≫ (prod.map f g).left ≫
      (Over.prodLeftIsoPullback P Q).hom ≫ pullback.fst P.hom Q.hom ≫ P.hom = _
    rw [Over.prodLeftIsoPullback_hom_fst_assoc]
    change (Over.prodLeftIsoPullback C B).inv ≫ ((prod.map f g) ≫ prod.fst).left ≫ P.hom = _
    rw [prod.map_fst]
    change (Over.prodLeftIsoPullback C B).inv ≫ (prod.fst (X := C) (Y := B)).left ≫ f.left ≫ P.hom = _
    rw [Over.w f, Over.prodLeftIsoPullback_inv_fst_assoc]
    rfl⟩
  have : IsClosedImmersion t := by
    dsimp only [t]
    infer_instance
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R t

/-- A supplied projective scheme over a field remains projective under an arbitrary scalar
endomorphism, so in particular under the twist in the Frobenius calculation. -/
theorem isProjectiveOver_scalar_twist {K : Type u} [Field K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [Y.IsProjectiveOver K]
    (σ : Spec (.of K) ⟶ Spec (.of K)) :
    let f := Y ↘ Spec (.of K)
    letI : (pullback f σ).Over (Spec (.of K)) := ⟨pullback.snd f σ⟩
    (pullback f σ).IsProjectiveOver K := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective σ
  let : Algebra K K := a.hom.toAlgebra
  exact isProjectiveOver_of_isPullbackSpecAlgebraMap
    (R := K) (S := K) (IsPullback.of_hasPullback _ _)

end

end GonalityDensity

#print axioms GonalityDensity.isProjectiveOver_product
#print axioms GonalityDensity.isProjectiveOver_scalar_twist
