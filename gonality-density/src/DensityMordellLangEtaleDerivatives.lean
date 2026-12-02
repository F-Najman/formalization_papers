import DensityMordellLangImplicitArchimedean
import TauCeti.RingTheory.Derivation.FormallyEtale
import Mathlib.RingTheory.Derivation.Lie

/-!
# Coordinate derivations on an étale chart

Coordinate partial derivatives extend to the actual chart ring.
The extensions commute because their commutator vanishes on the
polynomial coordinates, which determine a derivation of the chart.
-/

open MvPolynomial

namespace GonalityDensity

noncomputable section

variable {k σ A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
variable [Algebra.FormallyEtale (MvPolynomial σ k) A]

/-- The coordinate originating from an affine polynomial chart. -/
def etaleCoordinate (i : σ) : A := algebraMap (MvPolynomial σ k) A (X i)

/-- The usual partial derivative extended to the étale coordinate ring. -/
def etaleCoordinateDerivation (i : σ) : Derivation k A A :=
  ((Algebra.linearMap (MvPolynomial σ k) A).compDer (pderiv i)).extendOfFormallyEtale A

theorem etaleCoordinateDerivation_algebraMap (i : σ) (P : MvPolynomial σ k) :
    etaleCoordinateDerivation (k := k) (A := A) i (algebraMap _ A P) =
      algebraMap _ A (pderiv i P) := by
  rw [etaleCoordinateDerivation, Derivation.extendOfFormallyEtale_algebraMap]
  rfl

theorem etaleCoordinateDerivation_coordinate (i j : σ) [DecidableEq σ] :
    etaleCoordinateDerivation (k := k) (A := A) i (etaleCoordinate (k := k) j) =
      if i = j then 1 else 0 := by
  unfold etaleCoordinate
  rw [etaleCoordinateDerivation_algebraMap, pderiv_X]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

/-- Coordinate directions commute on every function of an étale chart. -/
theorem etaleCoordinateDerivation_commute (i j : σ) :
    Function.Commute (etaleCoordinateDerivation (k := k) (A := A) i)
      (etaleCoordinateDerivation (k := k) (A := A) j) := by
  classical
  let D := etaleCoordinateDerivation (k := k) (A := A) i
  let E := etaleCoordinateDerivation (k := k) (A := A) j
  have h₀ : ⁅D, E⁆ = 0 := by
    apply Derivation.eq_of_formallyUnramified (S := MvPolynomial σ k)
    have hRest : (⁅D, E⁆).compAlgebraMap (MvPolynomial σ k) = 0 := by
      apply MvPolynomial.derivation_ext
      intro a
      change ⁅D, E⁆ (etaleCoordinate (k := k) a) = 0
      rw [Derivation.commutator_apply]
      simp only [D, E, etaleCoordinateDerivation_coordinate]
      split <;> split <;> simp
    intro P
    exact DFunLike.congr_fun hRest P
  intro a
  have h := DFunLike.congr_fun h₀ a
  rw [Derivation.commutator_apply, zero_apply] at h
  exact sub_eq_zero.mp h

section Field

omit [CommRing k]
variable {k' F : Type*} [Field k'] [Field F] [Algebra k' F] [Algebra k' A]
variable [Algebra (MvPolynomial σ k') A] [IsScalarTower k' (MvPolynomial σ k') A]
variable [Algebra.FormallyEtale (MvPolynomial σ k') A] [DecidableEq σ]

/-- Rémond's infinite-place derivative estimate on an actual étale
chart at a residue point where the implicit derivative is nonzero. -/
theorem abv_etaleCoordinateDerivative_specialization_le (v : AbsoluteValue F ℝ) (φ : A →ₐ[k'] F)
    (y : A) (P : MvPolynomial (Option σ) k')
    (hx : ∀ i : σ, v (φ (etaleCoordinate (k := k') i)) ≤ 1) (hy : v (φ y) ≤ 1)
    (hP : aeval (fun j => j.elim y (etaleCoordinate (k := k'))) P = 0)
    (hR : φ (aeval (fun j => j.elim y (etaleCoordinate (k := k'))) (pderiv none P)) ≠ 0)
    (i₀ : σ) (w : List σ) :
    let r := v (φ (aeval (fun j => j.elim y (etaleCoordinate (k := k'))) (pderiv none P)))
    let L := polynomialLength (pullbackAbsoluteValue v (algebraMap k' F)) P
    let d : ℝ := P.totalDegree
    v (φ (w.foldr (fun i z => etaleCoordinateDerivation (k := k') i z)
      (etaleCoordinateDerivation (k := k') i₀ y))) ≤
      d * (8 * d ^ 3) ^ w.length * (w.length.factorial : ℝ) * (L / r) ^ (2 * w.length + 1) :=
  abv_implicitDerivative_specialization_le v φ (etaleCoordinateDerivation (k := k'))
    (etaleCoordinate (k := k')) y (fun i j => etaleCoordinateDerivation_coordinate i j)
    hx hy P hP hR i₀ w

end Field
end
end GonalityDensity

#print axioms GonalityDensity.etaleCoordinateDerivation_coordinate
#print axioms GonalityDensity.etaleCoordinateDerivation_commute
#print axioms GonalityDensity.abv_etaleCoordinateDerivative_specialization_le
