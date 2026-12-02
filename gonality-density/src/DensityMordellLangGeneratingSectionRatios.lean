import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

/-!
# Ratios of generating sections

The ratio of two sections is a regular function on any open where the
denominator is a basis. Restriction preserves ratios and changing to
another denominator acts by the corresponding unit.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

private theorem le_nonvanishingLocus_restrict {U : X.Opens} (s : Γ(L.obj, ⊤))
    (h : U ≤ L.obj.nonvanishingLocus s) :
    U ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s) := by
  rw [nonvanishingLocus_map]
  exact le_inf le_rfl h

/-- The unique regular function expressing `t` in the basis `s` over `U`. -/
def sectionRatio {U : X.Opens} (s t : Γ(L.obj, ⊤))
    (h : U ≤ L.obj.nonvanishingLocus s) : Γ(X, U) :=
  Classical.choose (surjective_smul_of_le_nonvanishingLocus (le_nonvanishingLocus_restrict L s h)
    (L.obj.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op t))

theorem sectionRatio_smul {U : X.Opens} (s t : Γ(L.obj, ⊤))
    (h : U ≤ L.obj.nonvanishingLocus s) :
    sectionRatio L s t h • L.obj.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s =
      L.obj.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op t :=
  Classical.choose_spec (surjective_smul_of_le_nonvanishingLocus
    (le_nonvanishingLocus_restrict L s h)
    (L.obj.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op t))

theorem eq_sectionRatio {U : X.Opens} {s t : Γ(L.obj, ⊤)} (h : U ≤ L.obj.nonvanishingLocus s)
    (r : Γ(X, U))
    (hr : r • L.obj.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s =
      L.obj.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op t) :
    r = sectionRatio L s t h :=
  injective_smul_of_le_nonvanishingLocus (le_nonvanishingLocus_restrict L s h)
    (hr.trans (sectionRatio_smul L s t h).symm)

@[simp]
theorem sectionRatio_self {U : X.Opens} (s : Γ(L.obj, ⊤))
    (h : U ≤ L.obj.nonvanishingLocus s) : sectionRatio L s s h = 1 :=
  (eq_sectionRatio L h 1 (one_smul _ _)).symm

theorem sectionRatio_restrict {U V : X.Opens} (s t : Γ(L.obj, ⊤))
    (h : U ≤ L.obj.nonvanishingLocus s) (e : V ≤ U) :
    X.presheaf.map (homOfLE e).op (sectionRatio L s t h) = sectionRatio L s t (e.trans h) := by
  apply eq_sectionRatio
  have he := congrArg (L.obj.presheaf.map (homOfLE e).op) (sectionRatio_smul L s t h)
  have hComp : (homOfLE (show U ≤ ⊤ from le_top)).op ≫ (homOfLE e).op =
      (homOfLE (show V ≤ ⊤ from le_top)).op := Subsingleton.elim _ _
  simpa only [Scheme.Modules.map_smul, ← Functor.map_comp_apply, hComp] using he

theorem sectionRatio_mul {U : X.Opens} (s t z : Γ(L.obj, ⊤))
    (hs : U ≤ L.obj.nonvanishingLocus s) (ht : U ≤ L.obj.nonvanishingLocus t) :
    sectionRatio L s t hs * sectionRatio L t z ht = sectionRatio L s z hs := by
  apply eq_sectionRatio
  rw [mul_comm, mul_smul, sectionRatio_smul, sectionRatio_smul]

theorem isUnit_sectionRatio {U : X.Opens} (s t : Γ(L.obj, ⊤))
    (hs : U ≤ L.obj.nonvanishingLocus s) (ht : U ≤ L.obj.nonvanishingLocus t) :
    IsUnit (sectionRatio L s t hs) := by
  apply IsUnit.of_mul_eq_one (sectionRatio L t s ht)
  rw [sectionRatio_mul, sectionRatio_self]

theorem basicOpen_sectionRatio {U : X.Opens} (s t : Γ(L.obj, ⊤))
    (h : U ≤ L.obj.nonvanishingLocus s) :
    X.basicOpen (sectionRatio L s t h) = U ⊓ L.obj.nonvanishingLocus t := by
  have he := congrArg L.obj.nonvanishingLocus (sectionRatio_smul L s t h)
  rw [nonvanishingLocus_smul, nonvanishingLocus_map, nonvanishingLocus_map, inf_eq_left.mpr h,
    inf_eq_left.mpr (X.basicOpen_le _)] at he
  exact he

end
end GonalityDensity

#print axioms GonalityDensity.sectionRatio_restrict
#print axioms GonalityDensity.sectionRatio_mul
#print axioms GonalityDensity.basicOpen_sectionRatio
