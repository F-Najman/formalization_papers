import DensityMordellLangActualProjectiveJetOrCut
import Mathlib.RingTheory.Smooth.Locus
import DensityMordellLangGeometricallyIntegralInput

/-! # Smoothness at the prescribed rational point of the good chart -/

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace GonalityDensity

universe u

/-- The selected nonvanishing derivative locus is a smooth neighborhood
over the ground field. -/
theorem isSmoothAt_of_polynomial_formallyEtaleAway
    {k A : Type u} {σ : Type*} [Field k] [CommRing A] [Fintype σ]
    [Algebra k A] [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    [Algebra.FinitePresentation k A] (a : A) (χ : A →ₐ[k] k) (hχ : χ a ≠ 0)
    (hEt : Algebra.FormallyEtale (MvPolynomial σ k) (Localization.Away a)) :
    let p := RingHom.ker χ.toRingHom
    letI : p.IsPrime := RingHom.ker_isPrime _
    Algebra.IsSmoothAt k p := by
  intro p
  let hp : p.IsPrime := RingHom.ker_isPrime _
  let : Algebra.FormallyEtale (MvPolynomial σ k) (Localization.Away a) := hEt
  have H : Algebra.FormallySmooth k (Localization.Away a) :=
    Algebra.FormallySmooth.comp k (MvPolynomial σ k) _
  let q : PrimeSpectrum A := ⟨p,hp⟩
  have hq : q ∈ PrimeSpectrum.basicOpen a := hχ
  exact Algebra.basicOpen_subset_smoothLocus_iff.mpr H hq

set_option backward.isDefEq.respectTransparency false in
/-- An integral factor containing the good chart is geometrically integral,
because the prescribed rational point lies in its smooth locus. -/
theorem geometricallyIntegral_of_formallyEtaleAway_chart
    {k A : Type u} {σ : Type*} [Field k] [PerfectField k] [CommRing A] [Fintype σ]
    [Algebra k A] [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    [Algebra.FinitePresentation k A] (a : A) (χ : A →ₐ[k] k) (hχ : χ a ≠ 0)
    (hEt : Algebra.FormallyEtale (MvPolynomial σ k) (Localization.Away a))
    (X : Over (Spec (CommRingCat.of k))) [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (j : Spec (CommRingCat.of A) ⟶ X.left) [IsOpenImmersion j]
    (hj : j ≫ X.hom = Spec.algebraMap k A) : GeometricallyIntegral X.hom := by
  let R := Localization.Away a
  let : Algebra.FormallyEtale (MvPolynomial σ k) R := hEt
  have : Algebra.FormallySmooth k R := Algebra.FormallySmooth.comp k (MvPolynomial σ k) R
  let : Algebra.FinitePresentation A R := IsLocalization.Away.finitePresentation a
  let : Algebra.Smooth k R := ⟨inferInstance, Algebra.FinitePresentation.trans k A R⟩
  let q := Spec.algebraMap A R
  have hq : q ≫ j ≫ X.hom = Spec.algebraMap k R := by
    rw [hj]
    dsimp only [q, Spec.algebraMap]
    rw [← Spec.map_comp]
    congr 1
  let χ' : R →ₐ[k] k := IsLocalization.liftAlgHom (M := Submonoid.powers a)
    (f := χ) (fun u => by obtain ⟨t,ht⟩ := u.property; rw [← ht,map_pow];
                          exact (isUnit_iff_ne_zero.mpr hχ).pow t)
  let r := Spec.map (CommRingCat.ofHom χ'.toRingHom)
  let B := Spec (CommRingCat.of k)
  have hr : r ≫ Spec.algebraMap k R = 𝟙 B := by
    rw [Spec.algebraMap,← Spec.map_comp,← Spec.map_id]
    congr 1
    ext x
    exact χ'.commutes x
  let s : Over.mk (𝟙 B) ⟶ X :=
    Over.homMk (r ≫ q ≫ j) (by change (r ≫ q ≫ j) ≫ X.hom = 𝟙 B; rw [Category.assoc,Category.assoc,hq,hr])
  have hSmooth : Smooth ((q ≫ j) ≫ X.hom) := by
    rw [Category.assoc,hq,Spec.algebraMap,HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hpt : evaluateSection s ∈ X.hom.smoothLocus := by
    let x := r (IsLocalRing.closedPoint k)
    have h := Set.mem_univ (α := Spec (CommRingCat.of R)) x
    have := hSmooth
    have hs : x ∈ ((q ≫ j) ≫ X.hom).smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]
      exact h
    rw [Scheme.Hom.mem_smoothLocus,Scheme.Hom.stalkMap_comp,CommRingCat.hom_comp] at hs
    have hIso : IsIso ((q ≫ j).stalkMap x) := inferInstance
    have hs' := (RingHom.FormallySmooth.respectsIso.cancel_right_isIso
      (X.hom.stalkMap ((q ≫ j) x)) ((q ≫ j).stalkMap x)).mp hs
    exact hs'
  exact geometricallyIntegral_of_smooth_rationalPoint X s hpt

/-- The good affine chart itself is geometrically integral. Its finite
projection supplies the ground-field finite presentation. -/
theorem geometricallyIntegral_spec_of_polynomial_formallyEtaleAway
    {k A : Type u} {σ : Type*} [Field k] [PerfectField k] [CommRing A] [IsDomain A] [Fintype σ]
    [Algebra k A] [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    [Module.Finite (MvPolynomial σ k) A]
    (a : A) (χ : A →ₐ[k] k) (hχ : χ a ≠ 0)
    (hEt : Algebra.FormallyEtale (MvPolynomial σ k) (Localization.Away a)) :
    GeometricallyIntegral (Spec.algebraMap k A) := by
  let : Algebra.FiniteType k A := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k (MvPolynomial σ k)) inferInstance
  let : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let X := Over.mk (Spec.algebraMap k A)
  have : IsIntegral X.left := (affine_isIntegral_iff _).mpr inferInstance
  have : LocallyOfFiniteType X.hom := by
    change LocallyOfFiniteType (Spec.algebraMap k A)
    rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact geometricallyIntegral_of_formallyEtaleAway_chart a χ hχ hEt X
    (𝟙 _) (Category.id_comp _)

#print axioms isSmoothAt_of_polynomial_formallyEtaleAway
#print axioms geometricallyIntegral_of_formallyEtaleAway_chart
#print axioms geometricallyIntegral_spec_of_polynomial_formallyEtaleAway

end GonalityDensity
