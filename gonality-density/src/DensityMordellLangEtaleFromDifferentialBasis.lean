import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Etale.Kaehler
import TauCeti.RingTheory.Kaehler.Basic
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-! # Formal étaleness of smooth coordinate algebras with a differential basis -/

namespace GonalityDensity

open MvPolynomial KaehlerDifferential

universe u v w

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
  {σ : Type w}

/-- On a formally smooth algebra, a system of functions whose differentials are
a basis gives an actual formally étale polynomial coordinate map. -/
theorem formallyEtale_aeval_of_differential_basis [Algebra.FormallySmooth k A]
    (x : σ → A) (b : Module.Basis σ A Ω[A⁄k]) (hb : ∀ i, b i = D k A (x i)) :
    let a := (MvPolynomial.aeval (R := k) x).toRingHom
    letI : Algebra (MvPolynomial σ k) A := a.toAlgebra
    Algebra.FormallyEtale (MvPolynomial σ k) A := by
  intro a
  let : Algebra (MvPolynomial σ k) A := a.toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) A := IsScalarTower.of_algebraMap_eq
    (fun c ↦ (MvPolynomial.aeval_C x c).symm)
  apply TauCeti.formallyEtale_of_bijective_mapBaseChange (R := k)
  apply TauCeti.bijective_mapBaseChange_of_basis (mvPolynomialBasis k σ) b
  intro i
  rw [mvPolynomialBasis_apply, map_D, hb]
  congr 1
  exact MvPolynomial.aeval_X x i

section Local

open Matrix IsLocalRing Finset

variable [IsLocalRing A] [Algebra.FormallySmooth k A]
variable {ι : Type w} [Fintype ι] {n : ℕ}

/-- The ambient-coordinate tangent-frame rows, written in the dual of the given
local basis of Kähler differentials. -/
noncomputable def localTangentFrame (b : Module.Basis (Fin n) A Ω[A⁄k]) (x : ι → A) :
    Matrix ι (Fin n) (ResidueField A) :=
  fun i j ↦ residue A (b.repr (D k A (x i)) j)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- An integral projection with invertible tangent matrix on the residue field
is formally étale at the smooth local algebra. -/
theorem formallyEtale_linear_coordinates_of_tangent_det
    (b : Module.Basis (Fin n) A Ω[A⁄k]) (x : ι → A) (M : Fin n → ι → ℕ)
    (hdet : ((Matrix.of (fun i j ↦ (M i j : ResidueField A))) * localTangentFrame b x).det ≠ 0) :
    let y : Fin n → A := fun i ↦ ∑ j, (M i j : k) • x j
    let a := (MvPolynomial.aeval (R := k) y).toRingHom
    letI : Algebra (MvPolynomial (Fin n) k) A := a.toAlgebra
    Algebra.FormallyEtale (MvPolynomial (Fin n) k) A := by
  classical
  intro y a
  let T : Matrix (Fin n) (Fin n) A := fun i j ↦ b.repr (D k A (y i)) j
  have hT : T.map (residue A) =
      (Matrix.of (fun i j ↦ (M i j : ResidueField A))) * localTangentFrame b x := by
    ext i j
    change residue A (b.repr (D k A (∑ l, (M i l : k) • x l)) j) =
      ∑ l, (M i l : ResidueField A) * residue A (b.repr (D k A (x l)) j)
    simp only [map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [show D k A ((M i l : k) • x l) = (M i l : k) • D k A (x l) from
      (D k A).toLinearMap.map_smul _ _,
      ← IsScalarTower.algebraMap_smul A (M i l : k)]
    rw [show b.repr ((algebraMap k A (M i l : k)) • D k A (x l)) =
      (algebraMap k A (M i l : k)) • b.repr (D k A (x l)) from b.repr.map_smul _ _]
    rw [Finsupp.smul_apply, smul_eq_mul, map_mul, map_natCast, map_natCast]
  have hU : IsUnit T.det := by
    apply (residue_ne_zero_iff_isUnit T.det).mp
    rw [RingHom.map_det]
    change (T.map (residue A)).det ≠ 0
    rwa [hT]
  let e := Matrix.toLinearEquiv b T.transpose (by rwa [Matrix.det_transpose])
  let b' := b.map e
  have hb' (i : Fin n) : b' i = D k A (y i) := by
    change Matrix.toLin b b T.transpose (b i) = _
    rw [Matrix.toLin_self]
    exact b.sum_repr _
  exact (formallyEtale_aeval_of_differential_basis (k := k) (A := A) y b' hb')

/-- The tangent frame can be read in any field carrying the rational point.
For a rational point over the base field this is a matrix over the base field
itself and can be passed directly to bounded projection selection. -/
noncomputable def evaluatedTangentFrame {K : Type*} [Field K] (φ : A →+* K)
    (b : Module.Basis (Fin n) A Ω[A⁄k]) (x : ι → A) : Matrix ι (Fin n) K :=
  fun i j ↦ φ (b.repr (D k A (x i)) j)

omit [IsLocalRing A] [Algebra.FormallySmooth k A] [Fintype ι] in
theorem evaluatedTangentFrame_mulVec_injective {K : Type*} [Field K] (φ : A →+* K)
    (b : Module.Basis (Fin n) A Ω[A⁄k]) (x : ι → A)
    (hx : Submodule.span A (Set.range (fun i ↦ D k A (x i))) = ⊤) :
    Function.Injective (evaluatedTangentFrame φ b x).mulVec := by
  classical
  let : Algebra A K := φ.toAlgebra
  let W := evaluatedTangentFrame φ b x
  apply (LinearMap.ker_eq_bot.mp ?_ :
    Function.Injective (W.mulVecLin : (Fin n → K) →ₗ[K] (ι → K)))
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hv : W.mulVec v = 0 := hv
  let ℓ := b.constr A v
  have he (i : ι) : ℓ (D k A (x i)) = 0 := by
    have hh := congrFun hv i
    change (∑ j, φ (b.repr (D k A (x i)) j) * v j) = 0 at hh
    calc
      _ = ℓ (∑ j, b.repr (D k A (x i)) j • b j) := by rw [b.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, ℓ, Module.Basis.constr_basis, Algebra.smul_def]
        exact hh
  have hzero : (ℓ : Ω[A⁄k] →ₗ[A] K) = 0 := by
    ext z
    have hz : z ∈ ℓ.ker := by
      have hh : Submodule.span A (Set.range (fun i ↦ D k A (x i))) ≤ ℓ.ker :=
        Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact he i)
      rw [hx] at hh
      exact hh Submodule.mem_top
    exact hz
  funext j
  have hw := LinearMap.congr_fun hzero (b j)
  simpa only [ℓ, Module.Basis.constr_basis, LinearMap.zero_apply, Pi.zero_apply] using hw

set_option maxHeartbeats 800000 in
/-- The same étale branch criterion expressed using a rational-point evaluation
into a field. -/
theorem formallyEtale_linear_coordinates_of_evaluated_det
    {K : Type*} [Field K] (φ : A →+* K) (hφ : RingHom.ker φ = maximalIdeal A)
    (b : Module.Basis (Fin n) A Ω[A⁄k]) (x : ι → A) (M : Fin n → ι → ℕ)
    (hdet : ((Matrix.of (fun i j ↦ (M i j : K))) * evaluatedTangentFrame φ b x).det ≠ 0) :
    let y : Fin n → A := fun i ↦ ∑ j, (M i j : k) • x j
    let a := (MvPolynomial.aeval (R := k) y).toRingHom
    letI : Algebra (MvPolynomial (Fin n) k) A := a.toAlgebra
    Algebra.FormallyEtale (MvPolynomial (Fin n) k) A := by
  classical
  let ψ : ResidueField A →+* K := Ideal.Quotient.lift (maximalIdeal A) φ
    (fun z hz ↦ RingHom.mem_ker.mp (hφ.symm ▸ hz))
  have he : (((Matrix.of (fun i j ↦ (M i j : ResidueField A))) * localTangentFrame b x).map ψ) =
      (Matrix.of (fun i j ↦ (M i j : K))) * evaluatedTangentFrame φ b x := by
    rw [Matrix.map_mul]
    congr 1
    · ext i j
      exact map_natCast ψ (M i j)
  have hn : ((Matrix.of (fun i j ↦ (M i j : ResidueField A))) * localTangentFrame b x).det ≠ 0 := by
    intro h
    apply hdet
    have hh := congrArg ψ h
    rw [RingHom.map_det, map_zero] at hh
    change (((Matrix.of (fun i j ↦ (M i j : ResidueField A))) * localTangentFrame b x).map ψ).det = 0 at hh
    rwa [he] at hh
  exact formallyEtale_linear_coordinates_of_tangent_det b x M hn

end Local

end GonalityDensity

#print axioms GonalityDensity.formallyEtale_aeval_of_differential_basis

#print axioms GonalityDensity.formallyEtale_linear_coordinates_of_tangent_det

#print axioms GonalityDensity.evaluatedTangentFrame_mulVec_injective
#print axioms GonalityDensity.formallyEtale_linear_coordinates_of_evaluated_det
