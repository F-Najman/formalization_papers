import DensityMordellLangFinitePresentationSpecialization
import DensityMordellLangCriticalLayerOverRing
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic

/-! # Exact specialization of the low-monomial relation module -/

namespace GonalityDensity

open MvPolynomial Finset Submodule
open scoped TensorProduct

variable {R σ ι : Type*} [CommRing R] [IsNoetherianRing R] [Finite σ] [Fintype ι]

/-- Every specialization of an actual finite quotient presentation has the
same low-monomial relations, with coefficients specialized in the same way
as the original cuts. This statement does not require flatness or constant
fibre length. -/
theorem exists_lowMonomialRelations_for_every_specialization
    (F : ι → MvPolynomial σ R) (N : ℕ)
    (hSpan : Submodule.span R (Set.range (fun j : criticalLowMonomials σ N ↦
      Ideal.Quotient.mk (Ideal.span (Set.range F)) (monomial j.val 1))) = ⊤) :
    let B := criticalLowMonomials σ N
    ∃ T : Finset (B → R), ∀ {S : Type*} [CommRing S] [Algebra R S],
      let I := Ideal.span (Set.range (fun i ↦ map (algebraMap R S) (F i)))
      ∀ y : B → S,
        (∑ j : B, y j • Ideal.Quotient.mk I (monomial j.val 1)) = 0 ↔
          y ∈ Submodule.span S (Set.range (fun v : T ↦ fun j ↦ algebraMap R S (v.val j))) := by
  classical
  intro B
  let J := Ideal.span (Set.range F)
  let u (j : B) : MvPolynomial σ R ⧸ J := Ideal.Quotient.mk J (monomial j.val 1)
  let f := Fintype.linearCombination R u
  have hf : Function.Surjective f :=
    LinearMap.range_eq_top.mp ((Fintype.range_linearCombination _ _).trans hSpan)
  obtain ⟨T,hT⟩ := exists_relations_for_every_scalar_extension f hf
  refine ⟨T,?_⟩
  intro S _ _ I y
  have hJI : J.map (map (algebraMap R S)) = I := by
    change (Ideal.span (Set.range F)).map _ = _
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  let e := TensorProduct.piScalarRight R S S B
  let E := (J.tensorQuotientMvPolynomialEquiv (B := S)).trans (Ideal.quotientEquivAlgOfEq S hJI)
  let v (j : B) : MvPolynomial σ S ⧸ I := Ideal.Quotient.mk I (monomial j.val 1)
  let g := Fintype.linearCombination S v
  have hE (s : S) (j : B) : E (s ⊗ₜ[R] u j) = s • v j := by
    dsimp only [E, u, v]
    rw [AlgEquiv.trans_apply, Ideal.tensorQuotientMvPolynomialEquiv_tmul, map_smul,
      Ideal.quotientEquivAlgOfEq_mk, map_monomial, map_one]
  have hComp (x : S ⊗[R] (B → R)) : E (f.baseChange S x) = g (e x) := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | tmul s z =>
      rw [LinearMap.baseChange_tmul,
        show f z = ∑ j : B, z j • u j from Fintype.linearCombination_apply _ _ _]
      rw [TensorProduct.tmul_sum, map_sum]
      change _ = ∑ j : B, (e (s ⊗ₜ[R] z)) j • v j
      apply Finset.sum_congr rfl
      intro j _
      rw [TensorProduct.tmul_smul]
      change E ((z j • s) ⊗ₜ[R] u j) = _
      rw [hE]
      rfl
  have hIso : f.baseChange S (e.symm y) = 0 ↔ g y = 0 := by
    rw [← map_eq_zero_iff E E.injective, hComp, e.apply_symm_apply]
  exact hIso.symm.trans (hT y)

/-- A full top layer over a Noetherian ring gives exact low relations
simultaneously for all its polynomial-quotient specializations. -/
theorem exists_criticalLayerRelations_for_every_specialization
    (F : ι → MvPolynomial σ R) (d : ι → ℕ) (N : ℕ)
    (hD : ∀ i, (F i).totalDegree ≤ d i) (s : Finset (ι × (σ →₀ ℕ)))
    (hs : ∀ t ∈ s, t.2.degree + d t.1 = N+1)
    (hSpan : Submodule.span R (Set.range (fun t : s ↦ homogeneousComponent (N+1)
      (monomial t.val.2 1 * F t.val.1))) = homogeneousSubmodule σ R (N+1)) :
    let B := criticalLowMonomials σ N
    ∃ T : Finset (B → R), ∀ {S : Type*} [CommRing S] [Algebra R S],
      let I := Ideal.span (Set.range (fun i ↦ map (algebraMap R S) (F i)))
      ∀ y : B → S,
        (∑ j : B, y j • Ideal.Quotient.mk I (monomial j.val 1)) = 0 ↔
          y ∈ Submodule.span S (Set.range (fun v : T ↦ fun j ↦ algebraMap R S (v.val j))) := by
  have red := criticalLayer_decomposition_overRing F d N hD s hs hSpan
  exact exists_lowMonomialRelations_for_every_specialization F N
    (lowMonomials_span_quotient_of_layer_overRing F N s red)

end GonalityDensity

#print axioms GonalityDensity.exists_lowMonomialRelations_for_every_specialization
#print axioms GonalityDensity.exists_criticalLayerRelations_for_every_specialization
