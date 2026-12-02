import TauCeti.Algebra.Homology.ModuleCat.BaseChange
import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! # Semicontinuity for bounded flat cohomology complexes -/

open CategoryTheory Limits
open CochainComplex Module

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

/-- For a bounded complex of flat modules with finite cohomology, the dimension of each
cohomology of its residue-field base change is upper semicontinuous. -/
theorem upperSemicontinuous_finrank_homology_flatComplex
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hflat : ∀ i, Flat R (K.X i)) (hfin : ∀ i, Module.Finite R (K.homology i)) (i : ℤ) :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        (.up ℤ)).obj K).homology i) := by
  obtain ⟨P, ψ, _, _, hP, _, hψ⟩ := exists_quasiIso_finite_projective K a b hflat hfin
  have hPi : Module.Finite R (P.X i) := (hP i).1
  have hPj : Projective R (P.X ((ComplexShape.up ℤ).next i)) := (hP _).2
  have hs := P.upperSemicontinuous_finrank_homology_extendScalars
    (j := i) (k := (ComplexShape.up ℤ).next i) rfl
  convert hs using 2 with p
  let κ := p.asIdeal.ResidueField
  let F := (ModuleCat.extendScalars (algebraMap R κ)).mapHomologicalComplex (.up ℤ)
  have : QuasiIso (F.map ψ) := hψ κ (algebraMap R κ)
  exact (asIso (HomologicalComplex.homologyMap (F.map ψ) i)).toLinearEquiv.finrank_eq.symm

#print axioms upperSemicontinuous_finrank_homology_flatComplex

end
end GonalityDensity
