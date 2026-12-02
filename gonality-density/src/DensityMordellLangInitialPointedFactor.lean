import DensityMordellLangPrimeModelCartierBudget
import TauCeti.RingTheory.MvPolynomial.Ideal

/-! # Initial equations, codimension and degree budget for the embedded factor -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.SymmetricAlgebra MvPolynomial Finset

namespace GonalityDensity

universe u

variable {k σ : Type u} [Field k] [NumberField k] [Fintype σ] {N : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => MvPolynomial.homogeneousSubmodule σ k
local notation "S" => Spec (CommRingCat.of k)

omit [NumberField k] [Fintype σ] in
/-- The prime of a projective point lies strictly below the vertex prime
of the homogeneous cone; this also handles dimension-zero projective factors. -/
theorem projective_point_prime_lt_vertex (p : ProjectiveSpectrum G) :
    p.asHomogeneousIdeal.toIdeal < idealOfVars σ k := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [← MvPolynomial.ker_constantCoeff]
    intro f hf
    change constantCoeff f = 0
    by_contra hn
    have hc := homogeneousComponent_mem_of_mem p.asHomogeneousIdeal.isHomogeneous hf 0
    rw [homogeneousComponent_zero] at hc
    exact p.isPrime.ne_top (p.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem hc
      ((isUnit_iff_ne_zero.mpr hn).map (MvPolynomial.C : k →+* MvPolynomial σ k)))
  · intro he
    apply p.not_irrelevant_le
    change (HomogeneousIdeal.irrelevant G).toIdeal ≤ p.asHomogeneousIdeal.toIdeal
    rw [irrelevant_eq_span_X,he]

/-- An embedded integral variety gets the initial finite pure presentation,
the exact cone codimension, its projective dimension, its native integral
cone model and an initial Cartier degree budget, before any choice of
points, separated weights or auxiliary degrees. -/
theorem exists_initial_pointed_factor_presentation
    (idx : Fin (N+1) ≃ σ) (X : Over S) [IsIntegral X.left]
    (i : X.left ⟶ Proj G) [IsClosedImmersion i] (hi : i ≫ Proj.toSpecCoeff G = X.hom) :
    let j := polynomialProjToFinLinear (k:=k) idx
    let l := LineBundleClass.mk (projectiveTwistingLine k N 1)
    let p : ProjectiveSpectrum G := i (genericPoint X.left)
    ∃ (m D s d cap : ℕ) (F : Fin m → MvPolynomial σ k), (∀ b, ∃ t ≤ D, (F b).IsHomogeneous t) ∧
      let I := Ideal.span (Set.range F)
      I = p.asHomogeneousIdeal.toIdeal ∧ (∀ a ∈ I.minimalPrimes, a.height = s) ∧
      p.asHomogeneousIdeal.toIdeal ∈ I.minimalPrimes ∧ s+(d+1) = Fintype.card σ ∧
      Set.range i = closure {p} ∧ topologicalKrullDim X.left = (d : WithBot ℕ∞) ∧
      (∃ a : Proj p.asHomogeneousIdeal.quotientGrading ≅ X.left, a.hom ≫ i = projectiveConeInclusion p) ∧
      CartierCutChainDegreeBound d X (LineBundleClass.pullback (i ≫ j) l) cap := by
  intro j l p
  let P := p.asHomogeneousIdeal.toIdeal
  let s := P.height.toNat
  have hs : P.height = s := (ENat.natCast_toNat_eq_self.mpr Ideal.height_ne_top_of_isPrime).symm
  have hlt := Ideal.height_add_one_le_of_lt_of_isPrime (projective_point_prime_lt_vertex p)
  rw [MvPolynomial.height_eq_natCard_of_isMaximal (idealOfVars σ k),Nat.card_eq_fintype_card,hs] at hlt
  have hsn : s+1 ≤ Fintype.card σ := by exact_mod_cast hlt
  let d := Fintype.card σ - (s+1)
  have he : s+(d+1) = Fintype.card σ := by dsimp [d]; omega
  have hp : Set.range i = closure {p} := by
    change Set.range i = closure {i (genericPoint X.left)}
    rw [← Set.image_singleton,i.isClosedMap.closure_image_eq_of_continuous i.continuous,genericPoint_closure,Set.image_univ]
  have hDim : topologicalKrullDim X.left = (d : WithBot ℕ∞) := by
    rw [← topologicalKrullDim_range_of_isPreimmersion i,hp]
    apply projective_closure_dimension_of_cone
    simpa only [Nat.cast_add,Nat.cast_one] using cone_dimension_of_height P hs he
  have : IsClosedImmersion j := isClosedImmersion_polynomialProjToFinLinear idx
  have hOver : (i ≫ j) ≫ projToSpec k (Fin (N+1) → k) = X.hom := by
    rw [Category.assoc,polynomialProjToFinLinear_over,hi]
  obtain ⟨cap,hcap⟩ := exists_projective_cartierCutChain (N:=N) (d:=d) X (i ≫ j) hOver _
    (globallyGeneratedClass_pullback _ ⟨_,projectiveTwistingLine_globallyGenerated k N 1,rfl⟩) hDim.le
  obtain ⟨m,D,F,hF,hI⟩ := exists_finite_cone_equations p
  have hm : (Ideal.span (Set.range F)).minimalPrimes = {P} :=
    hI ▸ Ideal.minimalPrimes_eq_subsingleton_self
  refine ⟨m,D,s,d,cap,F,hF,hI,?_,hm ▸ Set.mem_singleton P,he,hp,hDim,?_,hcap⟩
  · intro a ha
    exact Set.mem_singleton_iff.mp (hm ▸ ha) ▸ hs
  · exact iso_between_reduced_closed_images (projectiveConeInclusion p) i
      ((range_projectiveConeInclusion p).trans hp.symm)

end GonalityDensity

#print axioms GonalityDensity.exists_initial_pointed_factor_presentation
