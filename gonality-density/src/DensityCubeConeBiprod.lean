import DensityCubeBiprodTransfer
import DensityCubeFibreDimension
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! # Boundedness, flatness, and fibre dimensions for the sum of the two faces -/

open CategoryTheory Limits ComplexShape HomologicalComplex

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : Type u} [CommRing R]
    (K L : CochainComplex (ModuleCat.{u} R) ℤ)

private def biprodToModuleProd (i : ℤ) :
    (K ⊞ L).X i ≃ₗ[R] (K.X i × L.X i) :=
  (biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

/-- The binary sum of bounded-below complexes is bounded below in the same degrees. -/
theorem isStrictlyGE_cochainBiprod (a : ℤ) [K.IsStrictlyGE a] [L.IsStrictlyGE a] :
    (K ⊞ L).IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  have := ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyGE a i hi)
  have := ModuleCat.subsingleton_of_isZero (L.isZero_of_isStrictlyGE a i hi)
  have := (biprodToModuleProd K L i).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- The binary sum of bounded-above complexes is bounded above in the same degrees. -/
theorem isStrictlyLE_cochainBiprod (b : ℤ) [K.IsStrictlyLE b] [L.IsStrictlyLE b] :
    (K ⊞ L).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  have := ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE b i hi)
  have := ModuleCat.subsingleton_of_isZero (L.isZero_of_isStrictlyLE b i hi)
  have := (biprodToModuleProd K L i).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- A binary sum of flat terms remains flat. -/
theorem flat_cochainBiprod_X (i : ℤ) [Module.Flat R (K.X i)] [Module.Flat R (L.X i)] :
    Module.Flat R ((K ⊞ L).X i) :=
  Module.Flat.of_linearEquiv (biprodToModuleProd K L i)

/-- Biproduct comparison of cohomology after any additive coefficient functor. -/
def homologyCochainBiprodLinearEquiv
    {S : Type u} [CommRing S] (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.Additive]
    (i : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (K ⊞ L)).homology i ≃ₗ[S]
      ((((F.mapHomologicalComplex (.up ℤ)).obj K).homology i) ×
        (((F.mapHomologicalComplex (.up ℤ)).obj L).homology i)) :=
  let G := F.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor (ModuleCat.{u} S) (.up ℤ) i
  let : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryProducts G
  (G.mapBiprod K L ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

/-- Finite cohomology is preserved under the sum of the two bounded face models. -/
theorem finite_homology_cochainBiprod (i : ℤ)
    [Module.Finite R (K.homology i)] [Module.Finite R (L.homology i)] :
    Module.Finite R ((K ⊞ L).homology i) := by
  let H := homologyFunctor (ModuleCat.{u} R) (.up ℤ) i
  let : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBinaryProducts H
  have : Module.Finite R (H.obj K) := inferInstanceAs (Module.Finite R (K.homology i))
  have : Module.Finite R (H.obj L) := inferInstanceAs (Module.Finite R (L.homology i))
  exact Module.Finite.equiv ((H.mapBiprod K L ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.symm)

#print axioms isStrictlyGE_cochainBiprod
#print axioms isStrictlyLE_cochainBiprod
#print axioms flat_cochainBiprod_X
#print axioms homologyCochainBiprodLinearEquiv
#print axioms finite_homology_cochainBiprod

end
end GonalityDensity
