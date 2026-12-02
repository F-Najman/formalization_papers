import DensityMordellLangDyadicProjectiveForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace GonalityDensity
universe u v
noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {σ : Type v}

set_option backward.isDefEq.respectTransparency false in
/-- Iteration preserves coordinate identities over a coefficient extension,
using the same chosen base-field forms. -/
theorem iterateCoordinateForms_represents_dyadic_overExtension {T : Type*} [AddMonoid T]
    (v : T → σ → L) (F : σ → MvPolynomial σ k) (hF : ∀ i, (F i).IsHomogeneous 4)
    (hdup : ∀ x, ∃ c : L, c ≠ 0 ∧
      (fun i ↦ MvPolynomial.aeval (v x) (F i)) = c • v (2 • x)) (n : ℕ) (x : T) :
    ∃ c : L, c ≠ 0 ∧ (fun i ↦ MvPolynomial.aeval (v x) (iterateCoordinateForms F n i)) =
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
    rw [iterateCoordinateForms,compEval,he,(hF i).aeval_smul_of_algebra,congrFun hdbl i]
    simp [Pi.smul_apply, smul_eq_mul, pow_succ' (2:ℕ), mul_smul]
    exact (mul_assoc _ _ _).symm

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- One tuple of base-field quartic forms works on the generic point group
over every extension, as well as over the ground field. -/
theorem exists_dyadicProjectiveForms_overExtensions {σ : Type u} [Finite σ] [Nontrivial σ]
    (J : AbelianVariety k) (f : J.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
      [IsClosedImmersion f]
    (hSym : LineBundleClass.pullback (ι[J.toOver]).left
      (LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k σ 1))) =
        LineBundleClass.pullback f (LineBundleClass.mk (polynomialProjectiveTwist k σ 1)))
    (hCube : CubicalLineBundleClass J (LineBundleClass.pullback f
      (LineBundleClass.mk (polynomialProjectiveTwist k σ 1)))) :
    ∃ m : ℕ, 0 < m ∧ ∃ (F : (Fin m → σ) → MvPolynomial (Fin m → σ) k),
      (∀ n i, (iterateCoordinateForms F n i).IsHomogeneous (4^n)) ∧
      ∀ (L : Type u) [Field L] [Algebra k L],
        let T := Additive (Over.mk (Spec.algebraMap k L) ⟶ J.toOver)
        ∀ (v : T → σ → L) (hv : ∀ x, v x ≠ 0),
        (∀ x, (Additive.toMul x).left ≫ f = polynomialProjectivePointOver (k := k) (v x) (hv x)) →
        ∀ n x, ∃ c : L, c ≠ 0 ∧
          (fun i ↦ MvPolynomial.aeval (projectivePowerCoordinates m (v x))
            (iterateCoordinateForms F n i)) =
              c • projectivePowerCoordinates m (v ((2^n : ℕ) • x)) := by
  classical
  let := Fintype.ofFinite σ
  obtain ⟨m,hm,p,_,hp⟩ := exists_projectiveDuplicationForms_of_cubicalEmbedding J f hSym hCube
  obtain ⟨F,hF,hlift⟩ := exists_quartic_forms_for_veronese_map (fun j ↦ (p j).val)
    (fun j ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mp (p j).property)
  refine ⟨m,hm,F,iterateCoordinateForms_homogeneous F 4 hF,?_⟩
  intro L _ _
  dsimp only
  intro v hv hCoordinates
  apply iterateCoordinateForms_represents_dyadic_overExtension
    (fun x ↦ projectivePowerCoordinates m (v x)) F hF
  intro x
  have hd : (Additive.toMul x).left ≫ ((𝟙 J.toOver : J.toOver ⟶ J.toOver) ^ 2).left =
      (Additive.toMul (2 • x)).left := by
    rw [← Over.comp_left, MonObj.comp_pow, Category.comp_id]
    rfl
  obtain ⟨c,hc,he⟩ := hp L (Additive.toMul x).left (v x) (hv x) (v (2 • x)) (hv (2 • x))
    (hCoordinates x) (by rw [← Category.assoc, hd]; exact hCoordinates _)
  exact ⟨c,hc,funext fun j => (hlift (v x) j).trans (congrFun he j)⟩

end
end GonalityDensity

#print axioms GonalityDensity.exists_dyadicProjectiveForms_overExtensions
