import DensityCubeCohomologySemicontinuity
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The finite cohomology of a restriction cone and its fibre bounds -/

open CategoryTheory Limits
open CochainComplex CategoryTheory.Pretriangulated

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

local instance {R : Type u} [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

private theorem moduleFinite_of_exact_middle
    {R : Type u} [CommRing R] [IsNoetherianRing R] (S : ShortComplex (ModuleCat.{u} R))
    [Module.Finite R S.X₁] [Module.Finite R S.X₃] (hS : S.Exact) :
    Module.Finite R S.X₂ := by
  have hEqu := (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp hS
  apply Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom.rangeRestrict)
  · apply LinearMap.exact_iff.mpr
    rw [LinearMap.ker_rangeRestrict]
    exact hEqu.symm
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, rfl⟩

section Triangles

variable {R : Type u} [CommRing R]

private abbrev cohomologicalTerm (T : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj T

private abbrev derivedCohomologyIso (K : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    cohomologicalTerm (DerivedCategory.Q.obj K) i ≅ K.homology i :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app K

private abbrev derivedConeTriangle
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) :=
  DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle φ)

/-- The cone of a cochain map between complexes with finite cohomology has finite cohomology
over a noetherian ring. -/
theorem finite_homology_restrictionCone [IsNoetherianRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L)
    (hK : ∀ i, Module.Finite R (K.homology i)) (hL : ∀ i, Module.Finite R (L.homology i))
    (i : ℤ) :
    Module.Finite R ((mappingCone φ).homology i) := by
  let T := derivedConeTriangle φ
  have hT := DerivedCategory.mappingCone_triangle_distinguished φ
  let eL := (derivedCohomologyIso L i).toLinearEquiv
  let eK := (derivedCohomologyIso K (i + 1)).toLinearEquiv
  let eE := (derivedCohomologyIso (mappingCone φ) i).toLinearEquiv
  have h₁ : Module.Finite R (cohomologicalTerm T.obj₂ i) := by
    have := hL i
    exact Module.Finite.equiv eL.symm
  have h₃ : Module.Finite R (cohomologicalTerm T.obj₁ (i + 1)) := by
    have := hK (i + 1)
    exact Module.Finite.equiv eK.symm
  have h₂ : Module.Finite R (cohomologicalTerm T.obj₃ i) :=
    moduleFinite_of_exact_middle _
      (DerivedCategory.HomologySequence.exact₃ T hT i (i + 1))
  have : Module.Finite R (cohomologicalTerm (DerivedCategory.Q.obj (mappingCone φ)) i) := h₂
  exact Module.Finite.equiv eE

/-- The fibre dimension of a cone of bounded flat complexes is upper semicontinuous. -/
theorem upperSemicontinuous_finrank_homology_restrictionCone [IsNoetherianRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) (a b : ℤ)
    [K.IsStrictlyGE a] [L.IsStrictlyGE a] [K.IsStrictlyLE b] [L.IsStrictlyLE b]
    (hFlatK : ∀ i, Module.Flat R (K.X i)) (hFlatL : ∀ i, Module.Flat R (L.X i))
    (hK : ∀ i, Module.Finite R (K.homology i)) (hL : ∀ i, Module.Finite R (L.homology i))
    (i : ℤ) :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
      ((mappingCone (((ModuleCat.extendScalars
        (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex (.up ℤ)).map φ)).homology i) := by
  let E := mappingCone φ
  have hEa : E.IsStrictlyGE (a - 1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro j hj
    exact (mappingCone.isZero_X_iff φ j).mpr
      ⟨K.isZero_of_isStrictlyGE a (j + 1) (by omega), L.isZero_of_isStrictlyGE a j (by omega)⟩
  have hEb : E.IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro j hj
    exact (mappingCone.isZero_X_iff φ j).mpr
      ⟨K.isZero_of_isStrictlyLE b (j + 1) (by omega), L.isZero_of_isStrictlyLE b j hj⟩
  have : ∀ j, Module.Flat R (K.X j) := hFlatK
  have : ∀ j, Module.Flat R (L.X j) := hFlatL
  have hEflat (j : ℤ) : Module.Flat R (E.X j) :=
    CochainComplex.flat_mappingCone_X φ j
  have hs := upperSemicontinuous_finrank_homology_flatComplex E (a - 1) b hEflat
    (finite_homology_restrictionCone φ hK hL) i
  convert hs using 2 with p
  let e := mappingCone.mapHomologicalComplexIso φ (ModuleCat.extendScalars
    (algebraMap R p.asIdeal.ResidueField))
  exact (((HomologicalComplex.homologyFunctor _ (.up ℤ) i).mapIso e).toLinearEquiv.finrank_eq).symm

end Triangles

section LinearDimensions

variable {k : Type u} [Field k]

private theorem finrank_middle_le_add_of_exact (S : ShortComplex (ModuleCat.{u} k))
    [Module.Finite k S.X₁] [Module.Finite k S.X₂] [Module.Finite k S.X₃] (hS : S.Exact) :
    Module.finrank k S.X₂ ≤ Module.finrank k S.X₁ + Module.finrank k S.X₃ := by
  have hd := LinearMap.finrank_range_add_finrank_ker S.g.hom
  have h₁ := LinearMap.finrank_range_add_finrank_ker S.f.hom
  have h₃ := Submodule.finrank_le (LinearMap.range S.g.hom)
  rw [← (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp hS] at hd
  omega

private theorem finrank_middle_eq_add_of_shortExact (S : ShortComplex (ModuleCat.{u} k))
    [Module.Finite k S.X₂] (hS : S.ShortExact) :
    Module.finrank k S.X₂ = Module.finrank k S.X₁ + Module.finrank k S.X₃ := by
  have hd := LinearMap.finrank_range_add_finrank_ker S.g.hom
  have hi : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  have hs : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
  rw [← (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp hS.exact,
    ← (LinearEquiv.ofInjective S.f.hom hi).finrank_eq,
    LinearMap.range_eq_top.mpr hs, finrank_top] at hd
  omega

variable (T : Triangle (DerivedCategory (ModuleCat.{u} k))) (hT : T ∈ distTriang _) (i : ℤ)

include hT

/-- Exactness at the face term bounds its dimension by the sum of the ambient and cone dimensions. -/
theorem finrank_triangle_obj₂_le_add
    [Module.Finite k (cohomologicalTerm T.obj₁ i)]
    [Module.Finite k (cohomologicalTerm T.obj₂ i)]
    [Module.Finite k (cohomologicalTerm T.obj₃ i)] :
    Module.finrank k (cohomologicalTerm T.obj₂ i) ≤
      Module.finrank k (cohomologicalTerm T.obj₁ i) +
        Module.finrank k (cohomologicalTerm T.obj₃ i) :=
  finrank_middle_le_add_of_exact _ (DerivedCategory.HomologySequence.exact₂ T hT i)

/-- If the restriction on the ambient cohomology is injective in two consecutive degrees,
the cone dimension in the first degree is the codimension of its image in the face term. -/
theorem finrank_triangle_obj₂_eq_add_of_mono
    [Module.Finite k (cohomologicalTerm T.obj₂ i)]
    (h₀ : Mono ((DerivedCategory.homologyFunctor _ i).map T.mor₁))
    (h₁ : Mono ((DerivedCategory.homologyFunctor _ (i + 1)).map T.mor₁)) :
    Module.finrank k (cohomologicalTerm T.obj₂ i) =
      Module.finrank k (cohomologicalTerm T.obj₁ i) +
        Module.finrank k (cohomologicalTerm T.obj₃ i) := by
  let S := ShortComplex.mk
    ((DerivedCategory.homologyFunctor _ i).map T.mor₁)
    ((DerivedCategory.homologyFunctor _ i).map T.mor₂)
    (by simp only [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero])
  have hδ : DerivedCategory.HomologySequence.δ T i (i + 1) = 0 :=
    (cancel_mono ((DerivedCategory.homologyFunctor _ (i + 1)).map T.mor₁)).mp (by
      rw [DerivedCategory.HomologySequence.δ_comp T hT i (i + 1) rfl, zero_comp])
  have he := DerivedCategory.HomologySequence.exact₃ T hT i (i + 1)
  have hk : Epi S.g := he.epi_f_iff.mpr hδ
  exact finrank_middle_eq_add_of_shortExact S
    (ShortComplex.ShortExact.mk' (DerivedCategory.HomologySequence.exact₂ T hT i) h₀ hk)

end LinearDimensions

#print axioms finite_homology_restrictionCone
#print axioms upperSemicontinuous_finrank_homology_restrictionCone
#print axioms finrank_triangle_obj₂_le_add
#print axioms finrank_triangle_obj₂_eq_add_of_mono

end
end GonalityDensity
