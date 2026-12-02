import DensityMordellLangEulerPolynomialAllLines
import DensityMordellLangVolumeHomogeneity

/-!
# A homogeneous weight polynomial for actual Euler coefficients

The exponents of fixed line classes may themselves be homogeneous
integer polynomials in the weights. Then the coefficient of the top
Euler degree is a homogeneous polynomial in those weights.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [Infinite k] {N r : ℕ}

local notation "P" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k))
local notation "B" => Spec (CommRingCat.of k)

/-- The homogeneous weight polynomial whose specialization gives the
top Euler coefficient along the prescribed integer-weight direction. -/
theorem exists_geometric_leadingWeightPolynomial {X : Scheme.{u}} [X.Over B]
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver B]
    (d : ℕ) (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (A : InvertibleSheaf X) (hA : (LineBundleClass.mk A).IsAmple) (hAG : A.IsGloballyGenerated)
    (L : Fin r → InvertibleSheaf X) {σ : Type*} (p : Fin r → MvPolynomial σ ℤ)
    (t : ℕ) (hp : ∀ i, (p i).IsHomogeneous t) :
    ∃ W : MvPolynomial σ ℚ, W.IsHomogeneous (t * d) ∧ ∀ w : σ → ℤ,
      ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧
        Q.coeff d = MvPolynomial.eval (fun i => (w i : ℚ)) W ∧
        ∀ m : ℤ, Q.eval (m : ℚ) = (LineBundleClass.eulerCharBelow k
          ((∏ j, LineBundleClass.mk (L j) ^ MvPolynomial.eval w (p j)) ^ m) (N + 1) : ℚ) := by
  obtain ⟨Q, hQ, hEval⟩ := exists_eulerPolynomial_of_ample e d hd A hA hAG L
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let q (i : Fin r) := MvPolynomial.map f (p i)
  have hP (i : Fin r) : (q i).IsHomogeneous t := (hp i).map f
  refine ⟨leadingWeightPolynomial Q q d, isHomogeneous_leadingWeightPolynomial Q q d t hP,
    fun w => ?_⟩
  let w' (j : σ) : ℚ := w j
  let a (i : Fin r) : ℤ := MvPolynomial.eval w (p i)
  have heval (i : Fin r) : MvPolynomial.eval w' (q i) = (a i : ℚ) := by
    change MvPolynomial.eval w' (MvPolynomial.map f (p i)) = f (MvPolynomial.eval w (p i))
    rw [MvPolynomial.eval_map]
    change _ = f (MvPolynomial.eval₂Hom (RingHom.id ℤ) w (p i))
    rw [MvPolynomial.map_eval₂Hom, RingHom.comp_id]
    rfl
  let b (i : Fin r) := MvPolynomial.eval w' (q i)
  refine ⟨polynomialRay b Q, (natDegree_polynomialRay_le b Q).trans hQ,
    coeff_polynomialRay_eq_eval_leadingWeightPolynomial Q q d w', fun m => ?_⟩
  rw [eval_polynomialRay]
  let m' (i : Fin r) : ℤ := a i * m
  have hDir : (fun i => b i * (m : ℚ)) = fun i => (m' i : ℚ) := by
    funext i
    change MvPolynomial.eval w' (q i) * (m : ℚ) = ((a i * m : ℤ) : ℚ)
    rw [heval, Int.cast_mul]
  rw [hDir, hEval m']
  unfold eulerTwists
  simp only [m', a, zpow_mul, Finset.prod_zpow]

end
end GonalityDensity

#print axioms GonalityDensity.exists_geometric_leadingWeightPolynomial
