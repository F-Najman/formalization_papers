import DensityMordellLangLocalIndexLength
import DensityMordellLangCoordinateFlag

/-! # Transverse Taylor maps for arbitrary partitions of the variables -/

namespace GonalityDensity

open MvPolynomial IsLocalRing

/-- Formal Taylor substitution commutes with renaming the polynomial
variables, keeping the same formal coordinates. -/
theorem partialFormalTaylor_rename {k F σ τ η : Type*}
    [Field k] [Field F] [Algebra k F]
    (a : σ → F) (e : τ ⊕ η ≃ σ) (P : MvPolynomial (τ ⊕ η) k) :
    partialFormalTaylor a (e.injective.comp Sum.inl_injective) (MvPolynomial.rename e P) =
      partialFormalTaylor (a ∘ e) Sum.inl_injective P := by
  ext d
  rw [coeff_partialFormalTaylor, coeff_partialFormalTaylor,
    Finsupp.mapDomain_comp, MvPolynomial.hasseDeriv_rename e.injective, MvPolynomial.aeval_rename]

/-- The transverse Taylor map for any choice of independent coordinates is flat. -/
theorem flat_partialFormalTaylor_of_compl {k F σ : Type*}
    [Field k] [Field F] [Algebra k F] [Finite σ]
    (a : σ → F) (B : Set σ)
    (hInd : AlgebraicIndepOn k a B) :
    (partialFormalTaylor (k := k) a
      (Subtype.val_injective (p := fun i ↦ i ∈ Bᶜ))).Flat := by
  classical
  let e : (Bᶜ : Set σ) ⊕ B ≃ σ := (Equiv.sumComm _ _).trans (Equiv.sumCompl fun i : σ ↦ i ∈ B)
  let g := (MvPolynomial.renameEquiv k e).toRingEquiv
  let f := partialFormalTaylor (k := k) a (Subtype.val_injective (p := fun i ↦ i ∈ Bᶜ))
  have he' (x : B) : e (Sum.inr x) = x := rfl
  have hA : AlgebraicIndependent k ((a ∘ e) ∘ (Sum.inr : B → (Bᶜ : Set σ) ⊕ B)) := by
    convert hInd using 1
    ext x
    exact congrArg a (he' x)
  have hF := flat_partialFormalTaylor_sum (a ∘ e) hA
  have hcomp : f.comp g.toRingHom = partialFormalTaylor (k := k) (a ∘ e) Sum.inl_injective := by
    apply RingHom.ext
    intro P
    change f (MvPolynomial.rename e P) = _
    exact partialFormalTaylor_rename a e P
  have h := RingHom.Flat.comp (g := f.comp g.toRingHom)
    (f := g.symm.toRingHom) (RingHom.Flat.of_bijective g.symm.bijective) (hcomp.symm ▸ hF)
  have heq : (f.comp g.toRingHom).comp g.symm.toRingHom = f := by
    apply RingHom.ext
    intro x
    exact congrArg f (g.apply_symm_apply x)
  rwa [heq] at h

/-- For a choice of transcendence coordinates, the complementary variables
generate the extension of the evaluation ideal to the formal slice. -/
theorem evaluationPrime_map_partialFormalTaylor_compl
    {k F σ : Type*} [Field k] [Field F] [CharZero F] [Algebra k F] [Finite σ]
    (a : σ → F) (B : Set σ)
    (hAlg : ∀ i ∈ Bᶜ, IsAlgebraic (Algebra.adjoin k (a '' B)) (a i)) :
    (coordinateEvaluationPrime (k := k) a).map
        (partialFormalTaylor a (Subtype.val_injective (p := fun i ↦ i ∈ Bᶜ))) =
      maximalIdeal (MvPowerSeries (Bᶜ : Set σ) F) := by
  classical
  let e : (Bᶜ : Set σ) ⊕ B ≃ σ := (Equiv.sumComm _ _).trans (Equiv.sumCompl fun i : σ ↦ i ∈ B)
  let g := (MvPolynomial.renameEquiv k e).toRingEquiv
  let f := partialFormalTaylor (k := k) a (Subtype.val_injective (p := fun i ↦ i ∈ Bᶜ))
  have he' (x : B) : e (Sum.inr x) = x := rfl
  have hB : Set.range ((a ∘ e) ∘ (Sum.inr : B → (Bᶜ : Set σ) ⊕ B)) = a '' B := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.property, congrArg a (he' i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, congrArg a (he' ⟨i, hi⟩)⟩
  have hAlg' (i : (Bᶜ : Set σ)) : IsAlgebraic
      (Algebra.adjoin k (Set.range ((a ∘ e) ∘ (Sum.inr : B → (Bᶜ : Set σ) ⊕ B))))
      ((a ∘ e) (Sum.inl i)) := by
    rw [hB]
    exact hAlg i i.property
  have hcomp : f.comp g.toRingHom = partialFormalTaylor (k := k) (a ∘ e) Sum.inl_injective := by
    apply RingHom.ext
    intro P
    change f (MvPolynomial.rename e P) = _
    exact partialFormalTaylor_rename a e P
  have hp : (coordinateEvaluationPrime (k := k) (a ∘ e)).map g.toRingHom =
      coordinateEvaluationPrime (k := k) a := by
    change Ideal.map g (coordinateEvaluationPrime (k := k) (a ∘ e)) = _
    rw [← Ideal.comap_symm g]
    ext P
    rw [Ideal.mem_comap]
    change MvPolynomial.aeval (a ∘ e) (g.symm P) = 0 ↔ MvPolynomial.aeval a P = 0
    rw [← MvPolynomial.aeval_rename e a]
    exact Iff.of_eq (congrArg (fun x ↦ (MvPolynomial.aeval a x = 0)) (g.apply_symm_apply P))
  rw [← hp, Ideal.map_map, hcomp]
  exact evaluationPrime_map_partialFormalTaylor_eq_maximalIdeal (a ∘ e) hAlg'

end GonalityDensity

#print axioms GonalityDensity.partialFormalTaylor_rename
#print axioms GonalityDensity.flat_partialFormalTaylor_of_compl
#print axioms GonalityDensity.evaluationPrime_map_partialFormalTaylor_compl
