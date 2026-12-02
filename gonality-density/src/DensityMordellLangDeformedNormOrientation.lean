import DensityMordellLangDeformedCriticalBounds
import DensityMordellLangDVRFibreCharpoly

/-! # Compatibility of the two polynomial orientations of a deformed minor -/

namespace GonalityDensity

open MvPolynomial
open scoped Polynomial

variable {k : Type*} [Field k] {r : ℕ}

local notation "R₀" => MvPolynomial (Fin r) k
local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "E₀" => FractionRing K₀[X]

/-- View the determinant as a polynomial in the deformation parameter
with coefficients in the retained variable over the original function field. -/
noncomputable def deformationNormPolynomial (D : MvPolynomial (Fin ((r+1)+1)) k) :
    Polynomial (Polynomial K₀) :=
  (deformationPolynomial D).map (normVariableMap (K := K₀))

/-- The order of the first two variables is immaterial to generic
evaluation: moving the deformation coordinate out first and then
evaluating it gives the original retained-variable projection map. -/
theorem deformationNormPolynomial_generic (D : MvPolynomial (Fin ((r+1)+1)) k) :
    letI := deformationParameterAlgebra (k := k) (r := r)
    deformationParameterMap (k := K₀) ((algebraMap K₀[X] E₀) Polynomial.X)
      (deformationNormPolynomial D) = normVariableMap (K := E₀) D := by
  let := deformationParameterAlgebra (k := k) (r := r)
  change _ = _
  let ρ := Equiv.swap (0 : Fin ((r+1)+1)) (Fin.succ 0)
  let t := (algebraMap K₀[X] E₀) Polynomial.X
  let L : MvPolynomial (Fin ((r+1)+1)) k →+* E₀[X] :=
    (deformationParameterMap (k := K₀) t).comp
      ((Polynomial.mapRingHom (normVariableMap (K := K₀))).comp
        ((finSuccEquiv k (r+1)).toRingEquiv.toRingHom.comp (rename ρ).toRingHom))
  let R : MvPolynomial (Fin ((r+1)+1)) k →+* E₀[X] := normVariableMap (K := E₀)
  change L D = R D
  have halg : algebraMap (MvPolynomial (Fin (r+1)) k) E₀ =
      deformationParameterHom (r := r) := rfl
  have hscalar : algebraMap K₀ E₀ = (algebraMap K₀[X] E₀).comp Polynomial.C := by
    rw [IsScalarTower.algebraMap_eq K₀ K₀[X] E₀, Polynomial.algebraMap_eq]
  have hLe (i : Fin ((r+1)+1)) : L (X i) = deformationParameterMap t
      (Polynomial.map (normVariableMap (K := K₀)) (finSuccEquiv k (r+1) (X (ρ i)))) := by
    change deformationParameterMap t (Polynomial.map (normVariableMap (K := K₀))
      (finSuccEquiv k (r+1) (rename ρ (X i)))) = _
    rw [rename_X]
  have hR0 : R (X 0) = Polynomial.X := by simp [R, normVariableMap, finSuccEquiv_X_zero]
  have hRs (i : Fin (r+1)) : R (X i.succ) =
      Polynomial.C ((algebraMap (MvPolynomial (Fin (r+1)) k) E₀) (X i)) := by
    change Polynomial.map _ (finSuccEquiv k (r+1) (X i.succ)) = _
    rw [finSuccEquiv_X_succ, Polynomial.map_C]
  have hX (i : Fin ((r+1)+1)) : L (X i) = R (X i) := by
    refine Fin.cases ?_ (fun u ↦ Fin.cases ?_ (fun j ↦ ?_) u) i
    · have hρ : ρ 0 = Fin.succ 0 := Equiv.swap_apply_left _ _
      rw [hLe, hR0, hρ, finSuccEquiv_X_succ, Polynomial.map_C]
      simp [deformationParameterMap, normVariableMap, finSuccEquiv_X_zero]
    · have hρ : ρ (Fin.succ 0) = 0 := Equiv.swap_apply_right _ _
      rw [hLe, hRs, hρ, finSuccEquiv_X_zero, Polynomial.map_X]
      simp [t, halg, finSuccEquiv_X_zero, deformationParameterMap, deformationParameterHom]
    · have hρ : ρ (Fin.succ (Fin.succ j)) = Fin.succ (Fin.succ j) :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))
      rw [hLe, hRs, hρ, finSuccEquiv_X_succ, Polynomial.map_C]
      simp [normVariableMap, halg, hscalar, finSuccEquiv_X_succ,
        deformationParameterMap, deformationParameterHom]
  induction D using MvPolynomial.induction_on with
  | C a =>
    simp [L, R, normVariableMap, halg, hscalar, finSuccEquiv_apply,
      deformationParameterMap, deformationParameterHom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, hX]

private theorem normVariableMap_frac_injective :
    Function.Injective (normVariableMap (k := k) (K := K₀) (n := r)) :=
  (Polynomial.map_injective _ (IsFractionRing.injective R₀ K₀)).comp (finSuccEquiv k r).injective

/-- The first nonzero coefficient of the concrete determinant maps to the
first nonzero coefficient of its deformation-oriented function-field polynomial. -/
theorem deformationNormPolynomial_trailingCoeff
    (D : MvPolynomial (Fin ((r+1)+1)) k) (hD : D ≠ 0) :
    let T := deformationPolynomial D
    (deformationNormPolynomial D).trailingCoeff =
      normVariableMap (K := K₀) (T.coeff T.natTrailingDegree) := by
  intro T
  have hT : T ≠ 0 := by
    unfold T deformationPolynomial
    exact (map_ne_zero_iff _ (finSuccEquiv k (r+1)).injective).mpr
      ((map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).mpr hD)
  have hcoeff : T.coeff T.natTrailingDegree ≠ 0 :=
    Polynomial.coeff_natTrailingDegree_ne_zero.mpr hT
  let ψ := normVariableMap (k := k) (K := K₀) (n := r)
  have hψ := normVariableMap_frac_injective (k := k) (r := r)
  have hm : (T.map ψ).natTrailingDegree = T.natTrailingDegree := by
    have hc : (T.map ψ).coeff T.natTrailingDegree ≠ 0 := by
      rw [Polynomial.coeff_map, ← map_zero ψ]
      exact hψ.ne hcoeff
    have hTmap : T.map ψ ≠ 0 := by
      intro he
      rw [he, Polynomial.coeff_zero] at hc
      exact hc rfl
    apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hc)
    apply Polynomial.natTrailingDegree_le_of_ne_zero
    intro hz
    exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hTmap)
      (by rw [Polynomial.coeff_map, hz, map_zero])
  change (T.map ψ).coeff (T.map ψ).natTrailingDegree = _
  rw [hm, Polynomial.coeff_map]

end GonalityDensity

#print axioms GonalityDensity.deformationNormPolynomial_generic
#print axioms GonalityDensity.deformationNormPolynomial_trailingCoeff
