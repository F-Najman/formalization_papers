import DensityDivisorRepresentability
import DensityHilbertAffineCharts
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Polynomial ideals and affine Hilbert families

This file identifies ideals of the coefficient-extended polynomial ring with
ideal sheaves on the actual pullbacks used by Tau Ceti's Hilbert functor.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

namespace AffineHilbertComparison

open Scheme.IdealSheafData

variable (σ R B : Type u) [CommRing R] [CommRing B] [Algebra R B]

/-- The affine test object associated to an `R`-algebra. -/
abbrev affineTest : Over (Spec (.of R)) := Over.mk (Spec.algebraMap R B)

/-- Affine space over the affine Hilbert base. -/
abbrev affineSpaceMap := Spec.algebraMap R (MvPolynomial σ R)

/-- The native coefficient square identifies affine space on the test algebra with the
pullback of affine space over the original coefficient ring. -/
theorem isPullback_affineSpace :
    IsPullback (Spec.algebraMap B (MvPolynomial σ B))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R B))))
      (affineTest R B).hom (affineSpaceMap σ R) := by
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := R) (S := B)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R B (MvPolynomial σ R) (MvPolynomial σ B))

/-- The actual pullback used in the Hilbert functor is the spectrum of the
coefficient-extended polynomial ring. -/
def affineSpaceBaseChangeIso : Spec (.of (MvPolynomial σ B)) ≅
    pullback (affineTest R B).hom (affineSpaceMap σ R) :=
  (isPullback_affineSpace σ R B).isoPullback

/-- The canonical comparison preserves the structure map to the test scheme. -/
@[reassoc (attr := simp)]
theorem affineSpaceBaseChangeIso_hom_fst :
    (affineSpaceBaseChangeIso σ R B).hom ≫ pullback.fst (affineTest R B).hom (affineSpaceMap σ R) =
      Spec.algebraMap B (MvPolynomial σ B) :=
  (isPullback_affineSpace σ R B).isoPullback_hom_fst

/-- The canonical comparison preserves the map to the original affine space. -/
@[reassoc (attr := simp)]
theorem affineSpaceBaseChangeIso_hom_snd :
    (affineSpaceBaseChangeIso σ R B).hom ≫ pullback.snd (affineTest R B).hom (affineSpaceMap σ R) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R B))) :=
  (isPullback_affineSpace σ R B).isoPullback_hom_snd

/-- A ring ideal gives its associated ideal sheaf on the ring spectrum. -/
def specIdealEquiv (A : CommRingCat.{u}) : Ideal A ≃ (Spec A).IdealSheafData where
  toFun I := ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom)
  invFun I := (equivOfIsAffine I).map (Scheme.ΓSpecIso A).hom.hom
  left_inv I := by
    change (equivOfIsAffine (equivOfIsAffine.symm (I.map (Scheme.ΓSpecIso A).inv.hom))).map _ = _
    rw [OrderRingIso.apply_symm_apply, Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id,
      CommRingCat.hom_id, Ideal.map_id]
  right_inv I := by
    change equivOfIsAffine.symm (((equivOfIsAffine I).map (Scheme.ΓSpecIso A).hom.hom).map _) = I
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
      CommRingCat.hom_id, Ideal.map_id, OrderRingIso.symm_apply_apply]

/-- The spectrum correspondence is natural with respect to arbitrary ring maps. -/
theorem specIdealEquiv_comap {A C : CommRingCat.{u}} (g : A ⟶ C) (I : Ideal A) :
    (specIdealEquiv A I).comap (Spec.map g) = specIdealEquiv C (I.map g.hom) :=
  comap_ofIdealTop_map_ΓSpecIso_inv g I

/-- Polynomial ideals classify all closed subschemes in the affine test family. -/
def polynomialIdealEquiv : Ideal (MvPolynomial σ B) ≃
    (baseChangeIdealSheafFunctor (affineSpaceMap σ R)).obj (op (affineTest R B)) where
  toFun I := (specIdealEquiv _ I).comap (affineSpaceBaseChangeIso σ R B).inv
  invFun I := (specIdealEquiv _).symm (I.comap (affineSpaceBaseChangeIso σ R B).hom)
  left_inv I := by
    change (specIdealEquiv _).symm ((((specIdealEquiv _ I).comap
      (affineSpaceBaseChangeIso σ R B).inv)).comap (affineSpaceBaseChangeIso σ R B).hom) = I
    rw [← comap_comp, Iso.hom_inv_id, comap_id, Equiv.symm_apply_apply]
  right_inv I := by
    change ((specIdealEquiv _) ((specIdealEquiv _).symm
      (I.comap (affineSpaceBaseChangeIso σ R B).hom))).comap (affineSpaceBaseChangeIso σ R B).inv = I
    rw [Equiv.apply_symm_apply, ← comap_comp, Iso.inv_hom_id, comap_id]

variable {R B} {C : Type u} [CommRing C] [Algebra R C]

/-- A map of coefficient algebras induces a map of affine test schemes over the base. -/
def affineTestMap (g : B →ₐ[R] C) : affineTest R C ⟶ affineTest R B :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    change _ ≫ Spec.algebraMap R B = Spec.algebraMap R C
    rw [Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext r
    exact g.commutes r)

/-- The affine-space comparison commutes with arbitrary affine change of the test algebra. -/
@[reassoc]
theorem affineSpaceBaseChangeIso_hom_naturality (g : B →ₐ[R] C) :
    (affineSpaceBaseChangeIso σ R C).hom ≫
      ((Over.pullback (affineSpaceMap σ R)).map (affineTestMap g)).left =
    Spec.map (CommRingCat.ofHom (MvPolynomial.map g.toRingHom)) ≫
      (affineSpaceBaseChangeIso σ R B).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst,
      affineSpaceBaseChangeIso_hom_fst_assoc, affineSpaceBaseChangeIso_hom_fst, affineTestMap,
      Over.homMk_left, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦ (MvPolynomial.map_C g.toRingHom r).symm)
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd,
      affineSpaceBaseChangeIso_hom_snd, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change MvPolynomial.map (algebraMap R C) p =
      MvPolynomial.map g.toRingHom (MvPolynomial.map (algebraMap R B) p)
    rw [MvPolynomial.map_map, show g.toRingHom.comp (algebraMap R B) = algebraMap R C from
      RingHom.ext g.commutes]

/-- Under the polynomial correspondence, pullback of ideal sheaves is extension of ideals
along the polynomial coefficient map. This holds for arbitrary affine test algebras. -/
theorem polynomialIdealEquiv_naturality (g : B →ₐ[R] C) (I : Ideal (MvPolynomial σ B)) :
    (baseChangeIdealSheafFunctor (affineSpaceMap σ R)).map (affineTestMap g).op
        (polynomialIdealEquiv σ R B I) =
      polynomialIdealEquiv σ R C (I.map (MvPolynomial.map g.toRingHom)) := by
  let eB := affineSpaceBaseChangeIso σ R B
  let eC := affineSpaceBaseChangeIso σ R C
  let q := ((Over.pullback (affineSpaceMap σ R)).map (affineTestMap g)).left
  let q' := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := σ) g.toRingHom))
  have h : q ≫ eB.inv = eC.inv ≫ q' := by
    rw [← cancel_epi eC.hom]
    simp only [eB, eC, q, q', affineSpaceBaseChangeIso_hom_naturality_assoc, Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
  change ((specIdealEquiv _ I).comap eB.inv).comap q = _
  rw [← comap_comp, h, comap_comp, specIdealEquiv_comap]
  rfl

variable (R B)

private def quotientInclusion (I : Ideal (MvPolynomial σ B)) :
    Spec (.of (MvPolynomial σ B ⧸ I)) ⟶ pullback (affineTest R B).hom (affineSpaceMap σ R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ (affineSpaceBaseChangeIso σ R B).hom

private instance (I : Ideal (MvPolynomial σ B)) : IsClosedImmersion (quotientInclusion σ R B I) := by
  unfold quotientInclusion
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_quotient_mk (R := .of (MvPolynomial σ B)) I
  infer_instance

private theorem quotientInclusion_ker (I : Ideal (MvPolynomial σ B)) :
    (quotientInclusion σ R B I).ker = polynomialIdealEquiv σ R B I := by
  let k := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let e := affineSpaceBaseChangeIso σ R B
  have : IsClosedImmersion k := IsClosedImmersion.spec_of_quotient_mk (R := .of (MvPolynomial σ B)) I
  have hk : k.ker = specIdealEquiv _ I := by
    rw [Scheme.Hom.ker_Spec_map]
    simp only [CommRingCat.hom_ofHom, Ideal.mk_ker, specIdealEquiv, Equiv.coe_fn_mk]
  change (k ≫ e.hom).ker = (specIdealEquiv _ I).comap e.inv
  rw [← hk]
  apply ker_eq_comap_of_isPullback k
  exact IsPullback.of_vert_isIso (snd := 𝟙 _) ⟨by simp⟩

/-- The closed subscheme of the affine ideal sheaf is the spectrum of the polynomial quotient. -/
def polynomialIdealSubschemeIso (I : Ideal (MvPolynomial σ B)) :
    Spec (.of (MvPolynomial σ B ⧸ I)) ≅ (polynomialIdealEquiv σ R B I).subscheme := by
  let K := polynomialIdealEquiv σ R B I
  have hk : K.subschemeι.ker = (quotientInclusion σ R B I).ker :=
    K.ker_subschemeι.trans (quotientInclusion_ker σ R B I).symm
  letI := IsClosedImmersion.isIso_lift K.subschemeι (quotientInclusion σ R B I) hk
  exact asIso (IsClosedImmersion.lift K.subschemeι (quotientInclusion σ R B I) hk.le)

/-- The quotient-spectrum comparison is over the actual affine test scheme. -/
@[reassoc]
theorem polynomialIdealSubschemeIso_hom_structure (I : Ideal (MvPolynomial σ B)) :
    (polynomialIdealSubschemeIso σ R B I).hom ≫ (polynomialIdealEquiv σ R B I).subschemeι ≫
      pullback.fst (affineTest R B).hom (affineSpaceMap σ R) =
        Spec.algebraMap B (MvPolynomial σ B ⧸ I) := by
  dsimp only [polynomialIdealSubschemeIso, asIso_hom]
  rw [IsClosedImmersion.lift_fac_assoc, quotientInclusion, Category.assoc,
    affineSpaceBaseChangeIso_hom_fst]
  simp only [Spec.algebraMap, ← Spec.map_comp]
  congr 1

/-- A polynomial quotient with a basis of length `d` gives an actual point of
the finite flat Hilbert functor, over any affine test algebra. -/
def hilbertPointOfBasis {d : ℕ} (I : Ideal (MvPolynomial σ B))
    (b : Module.Basis (Fin d) B (MvPolynomial σ B ⧸ I)) :
    (finiteFlatHilbertSubfunctor (affineSpaceMap σ R) d).toFunctor.obj (op (affineTest R B)) := by
  let A := MvPolynomial σ B ⧸ I
  let h := Spec.algebraMap B A
  let p := (polynomialIdealEquiv σ R B I).subschemeι ≫
    pullback.fst (affineTest R B).hom (affineSpaceMap σ R)
  let e := polynomialIdealSubschemeIso σ R B I
  have he : e.hom ≫ p = h := polynomialIdealSubschemeIso_hom_structure σ R B I
  have : Module.Finite B A := Module.Finite.of_basis b
  have : Module.Free B A := Module.Free.of_basis b
  have : Module.FinitePresentation B A := Module.finitePresentation_of_projective B A
  have hf : IsFinite h := by
    change IsFinite (Spec.algebraMap B A)
    rw [Spec.algebraMap, IsFinite.SpecMap_iff]
    simpa [RingHom.finite_algebraMap]
  have hfl : Flat h := by
    change Flat (Spec.algebraMap B A)
    rw [Spec.algebraMap, Flat.SpecMap_iff]
    simpa only [CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff] using
      (inferInstance : Module.Flat B A)
  have hfp : LocallyOfFinitePresentation h := by
    change LocallyOfFinitePresentation (Spec.algebraMap B A)
    rw [Spec.algebraMap, LocallyOfFinitePresentation.SpecMap_iff]
    simpa only [CommRingCat.hom_ofHom, RingHom.finitePresentation_algebraMap] using
      (inferInstance : Algebra.FinitePresentation B A)
  have hp : IsFinite p := by
    rwa [← MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite) e.hom, he]
  have hpfl : Flat p := by
    rwa [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat) e.hom, he]
  have hpfp : LocallyOfFinitePresentation p := by
    rwa [← MorphismProperty.cancel_left_of_respectsIso (P := @LocallyOfFinitePresentation) e.hom, he]
  refine ⟨polynomialIdealEquiv σ R B I, hp, hpfl, hpfp, funext fun x ↦ ?_⟩
  have : Nontrivial B := (show PrimeSpectrum B from x).nontrivial
  change p.finrank x = d
  rw [← Scheme.Hom.finrank_comp_left_of_isIso e.hom, he]
  have hr := Scheme.Hom.finrank_SpecMap_algebraMap B A (show PrimeSpectrum B from x)
  rw [Module.rankAtStalk_eq_finrank_of_free] at hr
  refine hr.trans ?_
  change Module.finrank B A = d
  simpa using Module.finrank_eq_card_basis b

variable {R B} {d : ℕ} (W : Fin d → MvPolynomial σ R)

open Stacks.Hilbert.ChartAlgebra

/-- The values of a Hilbert chart on affine test schemes, expressed as a subtype
of Tau Ceti's finite flat Hilbert functor. -/
abbrev ActualAffineHilbertChart :=
  {Z : (finiteFlatHilbertSubfunctor (affineSpaceMap σ R) d).toFunctor.obj (op (affineTest R B)) //
    let I := (polynomialIdealEquiv σ R B).symm Z.val
    ∃ b : Module.Basis (Fin d) B (MvPolynomial σ B ⧸ I),
      ∀ l, b l = Ideal.Quotient.mk I (Wbar W B l)}

/-- The polynomial quotient chart and its ideal-sheaf version in the actual Hilbert functor
give equivalent descriptions of the same affine test points. -/
def actualAffineHilbertChartEquiv :
    AffineHilbertChartPoint W B ≃ ActualAffineHilbertChart σ (B := B) W where
  toFun I := ⟨hilbertPointOfBasis σ R B I.val I.property.choose,
    by
      change ∃ b : Module.Basis (Fin d) B
        (MvPolynomial σ B ⧸ (polynomialIdealEquiv σ R B).symm (polynomialIdealEquiv σ R B I.val)),
        ∀ l, b l = Ideal.Quotient.mk _ (Wbar W B l)
      rw [Equiv.symm_apply_apply]
      exact I.property⟩
  invFun Z := ⟨(polynomialIdealEquiv σ R B).symm Z.val.val, Z.property⟩
  left_inv I := by
    apply Subtype.ext
    exact Equiv.symm_apply_apply (polynomialIdealEquiv σ R B) I.val
  right_inv Z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Equiv.apply_symm_apply (polynomialIdealEquiv σ R B) Z.val.val

/-- A map from the Stacks chart algebra gives a point of the actual Hilbert functor. -/
def actualAffineHilbertChartPoint (ψ : Univ W →ₐ[R] B) :
    (finiteFlatHilbertSubfunctor (affineSpaceMap σ R) d).toFunctor.obj (op (affineTest R B)) :=
  (actualAffineHilbertChartEquiv σ W ((affineHilbertChartEquivAlgHom W).symm ψ)).val

/-- The affine chart map into the actual Hilbert functor commutes with arbitrary
base change between affine test schemes. -/
theorem actualAffineHilbertChartPoint_naturality (g : B →ₐ[R] C) (ψ : Univ W →ₐ[R] B) :
    (finiteFlatHilbertSubfunctor (affineSpaceMap σ R) d).toFunctor.map (affineTestMap g).op
      (actualAffineHilbertChartPoint σ W ψ) = actualAffineHilbertChartPoint σ W (g.comp ψ) := by
  apply Subtype.ext
  change (baseChangeIdealSheafFunctor (affineSpaceMap σ R)).map (affineTestMap g).op
      (polynomialIdealEquiv σ R B ((affineHilbertChartEquivAlgHom W).symm ψ).val) =
    polynomialIdealEquiv σ R C ((affineHilbertChartEquivAlgHom W).symm (g.comp ψ)).val
  rw [polynomialIdealEquiv_naturality, affineHilbertChartIdeal_map]

#print axioms isPullback_affineSpace
#print axioms polynomialIdealEquiv
#print axioms polynomialIdealEquiv_naturality
#print axioms polynomialIdealSubschemeIso_hom_structure
#print axioms hilbertPointOfBasis
#print axioms actualAffineHilbertChartEquiv
#print axioms actualAffineHilbertChartPoint_naturality

end AffineHilbertComparison

end

end GonalityDensity
