import DensityMordellLangProjectiveDifferenceLaws

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The projective sum/difference slice is valid over the actual field of a
generic point as soon as the point's two Segre presentations are supplied.
The common scalar is the scalar of the pair presentation times the chosen
coordinate of the other output to the indicated power. -/
theorem exists_projectiveSumOrDifferenceLaws_overExtensions (D : AbelianProjectiveHeightData J) :
    let f := abelianSegrePairEmbedding J D.embedding D.overBase
    let g := (abelianSumDifference J).left ≫ f
    ∃ m : ℕ, 0 < m ∧ ∃ P : Bool → D.index → (Fin m → D.index) → MvPolynomial (D.index × D.index) k,
      (∀ s i j, (P s i j).IsHomogeneous (2*m)) ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (q : Spec (.of L) ⟶ (J.toOver ⊗ J.toOver).left)
        (a₀ a₁ b₀ b₁ : D.index → L)
        (ha : segreCoordinates a₀ a₁ ≠ 0) (hb : segreCoordinates b₀ b₁ ≠ 0),
        q ≫ f = polynomialProjectivePointOver (k := k) (segreCoordinates a₀ a₁) ha →
        q ≫ g = polynomialProjectivePointOver (k := k) (segreCoordinates b₀ b₁) hb →
        ∀ s i,
          ∃ c : L, (c ≠ 0 ↔ (if s then b₁ i else b₀ i) ≠ 0) ∧
            (fun j => MvPolynomial.aeval (segreCoordinates a₀ a₁) (P s i j)) =
              c • projectivePowerCoordinates m (if s then b₀ else b₁) := by
  classical
  let := D.finiteIndex
  let := D.nontrivialIndex
  let := D.closedEmbedding
  let f := abelianSegrePairEmbedding J D.embedding D.overBase
  let s := abelianSumDifference J
  have : IsClosedImmersion f := isClosedImmersion_abelianSegrePairEmbedding J D.embedding D.overBase
  have hClass := abelianSumDifference_pullback_abelianSegrePairEmbedding J D.embedding D.overBase
    D.symmetricClass (segreTwistClassRelation k D.index)
  obtain ⟨m,hm,p,_,he⟩ := exists_projectiveForms_of_polarizedMorphism f (s.left ≫ f) 2 (by decide) hClass
  let word (s : Bool) (i : D.index) (j : Fin m → D.index) (z : Fin m) :=
    if s then (j z,i) else (i,j z)
  refine ⟨m,hm,fun s i j => (p (word s i j)).val,
    fun s i j => (MvPolynomial.mem_homogeneousSubmodule _ _).mp (p (word s i j)).property,?_⟩
  intro L _ _ q a₀ a₁ b₀ b₁ ha hb ha' hb' s i
  obtain ⟨c,hc,h⟩ := he L q _ ha _ hb ha' hb'
  refine ⟨c * (if s then b₁ i else b₀ i)^m, ?_, ?_⟩
  · rw [mul_ne_zero_iff, and_iff_right hc, pow_ne_zero_iff hm.ne']

  funext j
  change MvPolynomial.aeval _ (p (word s i j)).val = _
  rw [congrFun h (word s i j)]
  cases s <;> simp [projectivePowerCoordinates,segreCoordinates,Finset.prod_mul_distrib,
    Pi.smul_apply,smul_eq_mul,word] <;> ring

end
end GonalityDensity

#print axioms GonalityDensity.exists_projectiveSumOrDifferenceLaws_overExtensions
