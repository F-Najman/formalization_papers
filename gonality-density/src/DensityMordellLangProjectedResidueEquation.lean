import DensityMordellLangCoordinateFibreLength
import DensityMordellLangDeformedIsolatedBounds

/-! # Vanishing of the projected residue equation on the original component -/

namespace GonalityDensity

open MvPolynomial
open scoped Polynomial

variable {k σ : Type*} [Field k] {r : ℕ}

local notation "Base" => MvPolynomial (Fin r) k
local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "Orig" => MvPolynomial (σ ⊕ Fin r) k
local notation "Fibre" => MvPolynomial σ (FractionRing (MvPolynomial (Fin r) k))

/-- The retained coordinate followed by the independent projection parameters. -/
def projectionCoordinateList (v : σ) : Fin (r+1) → σ ⊕ Fin r :=
  Fin.cases (.inl v) Sum.inr

theorem coordinateFibreHom_projection (v : σ) (F : MvPolynomial (Fin (r+1)) k) :
    coordinateFibreHom (MvPolynomial.rename (projectionCoordinateList v) F) =
      Polynomial.aeval (MvPolynomial.X v : Fibre) (normVariableMap (K := K₀) F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp [coordinateFibreHom, normVariableMap, finSuccEquiv_apply, Polynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp,hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [projectionCoordinateList, coordinateFibreHom, normVariableMap, finSuccEquiv_X_zero]
    · simp [projectionCoordinateList, coordinateFibreHom, normVariableMap, finSuccEquiv_X_succ]

/-- Passing through a proper local cut and then its residue field recovers
the same ambient point. -/
theorem ker_localCutResidue {P : Type*} [CommRing P] (q I : Ideal P) [q.IsPrime]
    [IsLocalRing (localCutQuotient q I)] :
    let L := Localization.AtPrime q
    let J := I.map (algebraMap P L)
    let B := localCutQuotient q I
    RingHom.ker (((IsLocalRing.residue B).comp (Ideal.Quotient.mk J)).comp (algebraMap P L)) = q := by
  intro L J B
  rw [← RingHom.comap_ker, ← RingHom.comap_ker, IsLocalRing.ker_residue]
  have hM : ((IsLocalRing.maximalIdeal B).comap (Ideal.Quotient.mk J)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [IsLocalRing.eq_maximalIdeal hM]
  exact IsLocalization.AtPrime.under_maximalIdeal L q

/-- Evaluation in the residue field of a local cut algebra, as a map of
algebras over the generic parameter field. -/
noncomputable def localCutResidueMap {K P : Type*} [Field K] [CommRing P] [Algebra K P]
    (q I : Ideal P) [q.IsPrime] [IsLocalRing (localCutQuotient q I)] :
    P →ₐ[K] IsLocalRing.ResidueField (localCutQuotient q I) :=
  let L := Localization.AtPrime q
  let J := I.map (algebraMap P L)
  let B := localCutQuotient q I
  (Ideal.Quotient.mkₐ K (IsLocalRing.maximalIdeal B)).comp
      ((Ideal.Quotient.mkₐ K J).comp (IsScalarTower.toAlgHom K P L))

theorem ker_localCutResidueMap {K P : Type*} [Field K] [CommRing P] [Algebra K P]
    (q I : Ideal P) [q.IsPrime] [IsLocalRing (localCutQuotient q I)] :
    RingHom.ker (localCutResidueMap (K := K) q I).toRingHom = q := ker_localCutResidue q I

/-- A representative of the characteristic polynomial in a finite residue
field gives an actual equation on the contracted component. -/
theorem projected_equation_mem_contraction {E : Type*} [Field E] [Algebra K₀ E]
    [Module.Finite K₀ E] (η : Fibre →ₐ[K₀] E) (v : σ) (F : MvPolynomial (Fin (r+1)) k)
    (hass : Associated (normVariableMap (K := K₀) F) (Algebra.lmul K₀ E (η (MvPolynomial.X v))).charpoly) :
    MvPolynomial.rename (projectionCoordinateList v) F ∈
      (RingHom.ker η.toRingHom).comap (coordinateFibreHom (k := k) (σ := σ) (r := r)) := by
  rw [Ideal.mem_comap, RingHom.mem_ker, coordinateFibreHom_projection]
  change η (Polynomial.aeval (MvPolynomial.X v : Fibre) _) = 0
  rw [← Polynomial.aeval_algHom_apply]
  have h := map_dvd (Polynomial.aeval (R := K₀) (η (MvPolynomial.X v))) hass.symm.dvd
  exact zero_dvd_iff.mp (by simpa only [Algebra.aeval_self_charpoly_lmul] using h)

/-- The formula for the equation applies to a chosen original prime as soon
as its residue evaluation realizes the corresponding generic-fibre prime. -/
theorem projected_residue_equation_mem_original {E : Type*} [Field E] [Algebra K₀ E]
    [Module.Finite K₀ E] (η : Fibre →ₐ[K₀] E) (p : Ideal Orig) [p.IsPrime]
    (hi : AlgebraicIndependent k (residueCoordinates p ∘ Sum.inr))
    (hker : RingHom.ker η.toRingHom = p.map coordinateFibreHom)
    (v : σ) (F : MvPolynomial (Fin (r+1)) k)
    (hass : Associated (normVariableMap (K := K₀) F) (Algebra.lmul K₀ E (η (MvPolynomial.X v))).charpoly) :
    MvPolynomial.rename (projectionCoordinateList v) F ∈ p := by
  let ψ := coordinateFibreHom (k := k) (σ := σ) (r := r)
  let := ψ.toAlgebra
  have := coordinateFibre_isLocalization (k := k) (σ := σ) (r := r)
  have hc : (p.map ψ).comap ψ = p := IsLocalization.under_map_of_isPrime_disjoint
    coordinateParameterSet Fibre inferInstance (coordinateParameterSet_disjoint_of_independent p hi)
  have h := projected_equation_mem_contraction η v F hass
  rwa [hker,hc] at h

end GonalityDensity

#print axioms GonalityDensity.projected_residue_equation_mem_original
