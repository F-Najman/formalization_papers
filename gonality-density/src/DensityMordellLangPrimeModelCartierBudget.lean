import DensityMordellLangProjectivePrimeTransition
import DensityMordellLangReindexedLinearProjectiveChartOver
import DensityMordellLangHypersurfaceSectionChains

/-! # The selected cone component inherits the Cartier degree budget -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.SymmetricAlgebra
namespace GonalityDensity

universe u

variable {k σ : Type u} [Field k] [Infinite k] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => MvPolynomial.homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)

theorem iso_between_reduced_closed_images {X Y Z : Scheme.{u}} [IsReduced X] [IsReduced Y]
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (h : Set.range i = Set.range j) : ∃ t : X ≅ Y, t.hom ≫ j = i := by
  obtain ⟨f,hf⟩ := exists_lift_to_closed_of_reduced_range j i h.le
  obtain ⟨g,hg⟩ := exists_lift_to_closed_of_reduced_range i j h.ge
  exact ⟨⟨f,g,by rw [← cancel_mono i,Category.assoc,hg,hf,Category.id_comp],
    by rw [← cancel_mono j,Category.assoc,hf,hg,Category.id_comp]⟩,hf⟩

set_option backward.isDefEq.respectTransparency false in
/-- Starting with the chosen prime q of the new cone cut, produce its
integral closed projective model inside the old factor. The model comes
with its degree bound, its canonical identification with Proj of the
actual cone quotient, and its original projective coordinates. -/
theorem exists_projective_prime_model_cartier_budget
    (idx : Fin (N+1) ≃ σ) (X : Over S) [IsIntegral X.left]
    (i : X.left ⟶ Proj G) [IsClosedImmersion i] (hi : i ≫ Proj.toSpecCoeff G = X.hom)
    (p q : ProjectiveSpectrum G) (hp : Set.range i = closure {p})
    (hq : q ∈ closure ({p} : Set (Proj G)))
    (d b cap : ℕ) (hDim : topologicalKrullDim X.left ≤ ((d+1:ℕ) : WithBot ℕ∞))
    (Q : MvPolynomial σ k) (hQ : Q.IsHomogeneous b)
    (hQp : Q ∉ p.asHomogeneousIdeal) (hQq : Q ∈ q.asHomogeneousIdeal) :
    let j := polynomialProjToFinLinear (k:=k) idx
    let l := LineBundleClass.mk (projectiveTwistingLine k N 1)
    CartierCutChainDegreeBound (d+1) X (LineBundleClass.pullback (i ≫ j) l) cap →
    ∃ (Y : Over S) (f : Y.left ⟶ X.left) (a : Proj q.asHomogeneousIdeal.quotientGrading ≅ Y.left),
      IsClosedImmersion f ∧ IsIntegral Y.left ∧ f ≫ X.hom = Y.hom ∧
        a.hom ≫ f ≫ i = projectiveConeInclusion q ∧ Set.range (f ≫ i) = closure {q} ∧
        CartierCutChainDegreeBound d Y (LineBundleClass.pullback ((f ≫ i) ≫ j) l) (b*cap) := by
  intro j l hCap
  have : IsClosedImmersion j := isClosedImmersion_polynomialProjToFinLinear idx
  obtain ⟨F,hF⟩ := exists_native_form_of_projective_polynomial idx Q hQ
  let Z := i ⁻¹' (closure ({q} : Set (Proj G)))
  have hZ : IsClosed Z := isClosed_closure.preimage i.continuous
  have hq' : closure ({q} : Set (Proj G)) ⊆ Set.range i :=
    hp ▸ closure_minimal (Set.singleton_subset_iff.mpr hq) isClosed_closure
  have hj : (i ≫ j) ≫ projToSpec k (Fin (N+1) → k) = X.hom := by
    rw [Category.assoc,polynomialProjToFinLinear_over,hi]
  have htest (x : X.left) : (i ≫ j) x ∈ Proj.basicOpen _ F.val ↔ Q ∉ (i x).asHomogeneousIdeal := by
    rw [Scheme.Hom.comp_apply]
    change i x ∈ (polynomialProjToFinLinear (k:=k) idx ⁻¹ᵁ Proj.basicOpen
      (homogeneousSubmodule k (Fin (N+1) → k)) F.val) ↔ _
    rw [hF]
    rfl
  have hF' : ∃ x : X.left, (i ≫ j) x ∈ Proj.basicOpen _ F.val := by
    obtain ⟨x,hx⟩ : p ∈ Set.range i := hp ▸ subset_closure (Set.mem_singleton p)
    exact ⟨x,(htest x).mpr (hx ▸ hQp)⟩
  have hA (x : X.left) (hx : x ∈ Z) : (i ≫ j) x ∉ Proj.basicOpen _ F.val := by
    intro ht
    have hh : q.asHomogeneousIdeal ≤ (i x).asHomogeneousIdeal :=
      (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mpr hx
    exact (htest x).mp ht (hh hQq)
  obtain ⟨Y,f,hf,hred,hOver,hRange,hDegree⟩ := projective_cartierCutChain_of_homogeneous_form_closure
    X (i ≫ j) hj d b cap hDim F hF' Z hA hCap
  have hRange' : Set.range (f ≫ i) = closure {q} := by
    change Set.range (i ∘ f) = _
    rw [Set.range_comp,hRange,hZ.closure_eq,Set.image_preimage_eq_of_subset hq']
  obtain ⟨a,ha⟩ := iso_between_reduced_closed_images (projectiveConeInclusion q) (f ≫ i)
    ((range_projectiveConeInclusion q).trans hRange'.symm)
  refine ⟨Y,f,a,hf,IsIntegral.of_isIso a.hom,hOver,ha,hRange',?_⟩
  rw [Category.assoc,← LineBundleClass.pullback_comp]
  exact hDegree

end GonalityDensity

#print axioms GonalityDensity.exists_projective_prime_model_cartier_budget
