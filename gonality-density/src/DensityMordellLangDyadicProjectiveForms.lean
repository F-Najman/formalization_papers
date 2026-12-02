import DensityMordellLangVeroneseQuartic
import DensityMordellLangProjectiveDuplicationForms

/-! # Equations and coefficient heights for dyadic multiplication -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k σ : Type u} [Field k] [Fintype σ]

omit [Fintype σ] in
/-- Iteration of a homogeneous duplication formula respects the choice of
representative of each projective point. -/
theorem iterateCoordinateForms_represents_dyadic {T : Type*} [AddMonoid T]
    (v : T → σ → k) (F : σ → MvPolynomial σ k) (hF : ∀ i, (F i).IsHomogeneous 4)
    (hdup : ∀ x, ∃ c : k, c ≠ 0 ∧
      (fun i ↦ MvPolynomial.aeval (v x) (F i)) = c • v (2 • x)) (n : ℕ) (x : T) :
    ∃ c : k, c ≠ 0 ∧ (fun i ↦ MvPolynomial.aeval (v x) (iterateCoordinateForms F n i)) =
      c • v ((2^n : ℕ) • x) := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,by simp [iterateCoordinateForms]⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih
    obtain ⟨d,hd,hdbl⟩ := hdup ((2^n : ℕ) • x)
    refine ⟨c^4*d,mul_ne_zero (pow_ne_zero _ hc) hd,?_⟩
    funext i
    have compEval : MvPolynomial.aeval (v x) (MvPolynomial.aeval (iterateCoordinateForms F n) (F i)) =
        MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval (v x) (iterateCoordinateForms F n j)) (F i) := by
      rw [← AlgHom.comp_apply]
      congr 1
      ext j
      simp
    rw [iterateCoordinateForms,compEval,he,(hF i).aeval_smul,congrFun hdbl i]
    simp [Pi.smul_apply, smul_eq_mul, pow_succ' (2:ℕ), mul_smul]
    exact (mul_assoc _ _ _).symm

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "H" => MvPolynomial.homogeneousSubmodule σ k

/-- After one Veronese embedding the maps [2^n] on rational points are
given simultaneously by forms of degree 4^n. Their joint affine
coefficient height is bounded by the same growth factor. -/
theorem exists_dyadicProjectiveForms_of_cubicalEmbedding [Nontrivial σ] [NumberField k]
    (J : AbelianVariety k) (f : J.toScheme ⟶ Proj H) [IsClosedImmersion f]
    (hSym : LineBundleClass.pullback (ι[J.toOver]).left
      (LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k σ 1))) =
        LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k σ 1)))
    (hCube : CubicalLineBundleClass J (LineBundleClass.pullback f
      (LineBundleClass.mk (polynomialProjectiveTwist k σ 1))))
    (v : Additive ((𝟙_ (Over (Spec (.of k)))) ⟶ J.toOver) → σ → k)
    (hv : ∀ x, v x ≠ 0)
    (hCoordinates : ∀ x, polynomialProjectivePoint (v x) (hv x) =
      (Additive.toMul x).left ≫ f) :
    ∃ m : ℕ, 0 < m ∧ ∃ (F : (Fin m → σ) → MvPolynomial (Fin m → σ) k) (B : ℝ),
      0 ≤ B ∧ (∀ n i, (iterateCoordinateForms F n i).IsHomogeneous (4^n)) ∧
      (∀ (n : ℕ) x, ∃ c : k, c ≠ 0 ∧
        (fun i ↦ MvPolynomial.aeval (projectivePowerCoordinates m (v x)) (iterateCoordinateForms F n i)) =
          c • projectivePowerCoordinates m (v ((2^n : ℕ) • x))) ∧
      (∀ n : ℕ, ∀ {I : Type u} [Finite I] (i : I → (Fin m → σ)) (a : I → (Fin m → σ) →₀ ℕ),
        Height.logHeightAff (fun j ↦ (iterateCoordinateForms F n (i j)).coeff (a j)) ≤ (4:ℝ)^n*B) := by
  classical
  obtain ⟨m,hm,p,_,hp⟩ := exists_rationalProjectiveDuplicationForms_of_cubicalEmbedding J f hSym hCube v hv hCoordinates
  obtain ⟨F,hF,hlift⟩ := exists_quartic_forms_for_veronese_map (fun j ↦ (p j).val)
    (fun j ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mp (p j).property)
  obtain ⟨B,hB,hheight⟩ := exists_iterated_quartic_coefficient_height_bound F hF
  refine ⟨m,hm,F,B,hB,iterateCoordinateForms_homogeneous F 4 hF,?_,hheight⟩
  apply iterateCoordinateForms_represents_dyadic (fun x ↦ projectivePowerCoordinates m (v x)) F hF
  intro x
  obtain ⟨c,hc,he⟩ := hp x
  refine ⟨c,hc,?_⟩
  funext j
  exact (hlift (v x) j).trans (congrFun he j)

end GonalityDensity

#print axioms GonalityDensity.exists_dyadicProjectiveForms_of_cubicalEmbedding
