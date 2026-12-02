import DensityMordellLangPrimeModelCartierBudget
import DensityMordellLangTerminalProjectiveHeight

/-! # One proper descent step on a pointed integral projective factor -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.SymmetricAlgebra MvPolynomial Finset

namespace GonalityDensity

universe u

variable {k σ : Type u} [Field k] [NumberField k] [Fintype σ] [Nonempty σ] {m N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => MvPolynomial.homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- A proper original homogeneous equation through the rational point gives
the next integral projective factor in the descent. Its defining list gains
one equation, all components have the new codimension, its dimension falls
by one and its Cartier budget grows by at most the degree of the prescribed
cut on the selected component. All embeddings recover the original point. -/
theorem exists_pointed_projective_cut_step (idx : Fin (N+1) ≃ σ)
    (s d D L : ℕ) (hσ : s+(d+2) = Fintype.card σ) :
    ∃ V : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ F : Fin m → MvPolynomial σ k, (∀ i, ∃ t ≤ D, (F i).IsHomogeneous t) →
      let I := Ideal.span (Set.range F)
      (∀ q ∈ I.minimalPrimes, q.height = s) →
      ∀ (X : Over S) [IsIntegral X.left] (i : X.left ⟶ Proj G) [IsClosedImmersion i],
      i ≫ Proj.toSpecCoeff G = X.hom → ∀ p : ProjectiveSpectrum G,
      Set.range i = closure {p} → p.asHomogeneousIdeal.toIdeal ∈ I.minimalPrimes →
      ∀ (x : S ⟶ X.left) (Q : MvPolynomial σ k) (t : ℕ), 0 < t → t ≤ L →
      Q.IsHomogeneous t → Q ∉ p.asHomogeneousIdeal → Q ∈ (i (x (IsLocalRing.closedPoint k))).asHomogeneousIdeal →
      let j := polynomialProjToFinLinear (k:=k) idx
      let l := LineBundleClass.mk (projectiveTwistingLine k N 1)
      ∀ cap : ℕ, CartierCutChainDegreeBound (d+1) X (LineBundleClass.pullback (i ≫ j) l) cap →
      ∃ (g : ℕ) (T : MvPolynomial σ k), g ≤ V ∧ 0 < g ∧ T.IsHomogeneous g ∧
        T.logHeight ≤ K*(1 + Q.logHeight + ∑ b, (F b).logHeight) ∧
        let I' := Ideal.span (Set.range (Matrix.vecCons T F))
        (∀ a ∈ I'.minimalPrimes, a.height = s+1) ∧
        ∃ (q : ProjectiveSpectrum G) (Y : Over S) (f : Y.left ⟶ X.left) (y : S ⟶ Y.left)
          (a : Proj q.asHomogeneousIdeal.quotientGrading ≅ Y.left),
          IsClosedImmersion f ∧ IsIntegral Y.left ∧ f ≫ X.hom = Y.hom ∧ y ≫ f = x ∧
          a.hom ≫ f ≫ i = projectiveConeInclusion q ∧ Set.range (f ≫ i) = closure {q} ∧
          q.asHomogeneousIdeal.toIdeal ∈ I'.minimalPrimes ∧
          topologicalKrullDim Y.left = (d : WithBot ℕ∞) ∧
          CartierCutChainDegreeBound d Y (LineBundleClass.pullback ((f ≫ i) ≫ j) l) (t*cap) := by
  obtain ⟨V,K,hK,h⟩ := exists_uniform_projective_component_through (k:=k) (σ:=σ) (ι:=Fin m)
    (0:Fin (d+2)) hσ D L
  refine ⟨V,K,hK,?_⟩
  intro F hF I hI X _ i _ hi p hp hpI x Q t ht htL hQ hQp hQx j l cap hCap
  let z := i (x (IsLocalRing.closedPoint k))
  have hz : z ∈ closure {p} := hp ▸ Set.mem_range_self (x (IsLocalRing.closedPoint k))
  obtain ⟨g,hg,hg₀,T,hT,hTH,_,hAll,q,hspec,hqx,hqp,hqI,hqh⟩ :=
    h F hF hI p z hz hpI Q t ht htL hQ hQp hQx
  have hpDim : topologicalKrullDim X.left = ((d+1:ℕ) : WithBot ℕ∞) := by
    rw [← topologicalKrullDim_range_of_isPreimmersion i,hp]
    apply projective_closure_dimension_of_cone
    convert (cone_dimension_of_height p.asHomogeneousIdeal.toIdeal (hI _ hpI) hσ) using 1 <;> push_cast <;> ring
  have hc : q ∈ closure {p} := hspec.subset (subset_closure (Set.mem_singleton q))
  have hQq : Q ∈ q.asHomogeneousIdeal := (le_sup_right.trans hqp.le) (Ideal.mem_span_singleton_self Q)
  obtain ⟨Y,f,a,hf,hY,hBase,ha,hfRange,hCartier⟩ :=
    exists_projective_prime_model_cartier_budget idx X i hi p q hp hc d t cap hpDim.le Q hQ hQp hQq hCap
  have hYDim : topologicalKrullDim Y.left = (d : WithBot ℕ∞) := by
    rw [← topologicalKrullDim_range_of_isPreimmersion (f ≫ i),hfRange]
    apply projective_closure_dimension_of_cone
    simpa only [Nat.cast_add,Nat.cast_one] using
      (cone_dimension_of_height q.asHomogeneousIdeal.toIdeal (s:=s+1) (r:=d+1)
        (by simpa only [Nat.cast_add,Nat.cast_one] using hqh) (by omega))
  have hxf : Set.range x ⊆ Set.range f := by
    rintro _ ⟨z',rfl⟩
    have hpt : i (x z') ∈ Set.range (f ≫ i) := by
      rw [hfRange,Subsingleton.elim z' (IsLocalRing.closedPoint k)]
      exact hqx
    obtain ⟨u,hu⟩ := hpt
    exact ⟨u,i.isClosedEmbedding.injective hu⟩
  obtain ⟨y,hy⟩ := exists_lift_to_closed_of_reduced_range f x hxf
  have hdef : Ideal.span (Set.range (Matrix.vecCons T F)) = I ⊔ Ideal.span {T} := by
    simp only [Matrix.range_cons,Ideal.span_union,I,sup_comm]
  exact ⟨g,T,hg,hg₀,hT,hTH,hdef ▸ hAll,q,Y,f,y,a,hf,hY,hBase,hy,ha,hfRange,hdef ▸ hqI,hYDim,hCartier⟩

end GonalityDensity

#print axioms GonalityDensity.exists_pointed_projective_cut_step
