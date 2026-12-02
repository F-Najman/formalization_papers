import DensityMordellLangCoordinateEquationCount
import DensityMordellLangIsolatedComponentEquations
import DensityMordellLangDerivativeIsolatedPartition

/-! # Effective counting of the components of expected codimension -/

namespace GonalityDensity

open MvPolynomial Finset
open scoped Polynomial

/-- Count a family of distinct isolated closed points of a square cut. -/
theorem card_isolated_minimalPrimes_le {k ι : Type*} [Field k] [Fintype ι] {s r : ℕ}
    (f : Fin s → MvPolynomial (Fin s ⊕ Fin r) k) (d : Fin s → ℕ)
    (hd : ∀ j, (parameterFibreEquation (K := FractionRing (MvPolynomial (Fin r) k)) (f j)).totalDegree ≤ d j)
    (p : ι ↪ Ideal (MvPolynomial (Fin s) (FractionRing (MvPolynomial (Fin r) k))))
    (hmax : ∀ i, (p i).IsMaximal)
    (hmin : ∀ i, p i ∈ (Ideal.span (Set.range (fun j ↦
      parameterFibreEquation (K := FractionRing (MvPolynomial (Fin r) k)) (f j)))).minimalPrimes) :
    let N := ∑ j, (d j - 1)
    Fintype.card ι ≤ ((s+N).choose N)^s := by
  classical
  intro N
  choose g hg hdeg hvan using fun v ↦ exists_equation_for_all_isolated_maximalIdeals f v d hd
  refine (card_maximalIdeals_le_prod_coordinateEquation_degrees g hg p hmax ?_).trans ?_
  · intro j
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let : (p j).IsMaximal := hmax j
    exact hvan i (p j) (hmin j)
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod (s := (univ : Finset (Fin s))) (fun i _ ↦ hdeg i)

section Projection

variable {k τ : Type*} [Field k] [Fintype τ] {s : ℕ}

private theorem choose_component_projection (p : Ideal (MvPolynomial τ k)) [p.IsPrime]
    (hp : p.height = s) :
    ∃ e : (Fin s ⊕ Fin (Fintype.card τ-s)) ≃ τ,
      AlgebraicIndependent k (residueCoordinates p ∘ e ∘ Sum.inr) := by
  classical
  obtain ⟨r,pick,hdim,hi,hind,_⟩ := exists_mixedSlice_weighted_coordinates p (fun _ ↦ (0 : Fin 1))
  have hs : s+r = Fintype.card τ := by
    have hh := p.height_add_ringKrullDim_quotient_of_finiteType k
    rw [hp, hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add] at hh
    have hc : Fintype.card τ = Nat.card τ := Fintype.card_eq_nat_card
    rw [← hc] at hh
    change ((↑s + ↑r : ℕ∞) : WithBot ℕ∞) = ((Fintype.card τ : ℕ∞) : WithBot ℕ∞) at hh
    have hh' := WithBot.coe_injective hh
    rw [← Nat.cast_add] at hh'
    exact_mod_cast hh' 
  have heq : Fintype.card τ-s = r := by omega
  obtain ⟨e,he,_⟩ := exists_equiv_sum_of_residue_projection p pick hdim hi
  have hp' : p.height.toNat = s := by simp [hp]
  subst r
  let e' := (Equiv.sumCongr (finCongr hp'.symm) (Equiv.refl _)).trans e
  refine ⟨e', ?_⟩
  have hh : residueCoordinates p ∘ e' ∘ Sum.inr = residueCoordinates p ∘ pick :=
    funext (fun j ↦ congrArg (residueCoordinates p) (he j))
  rwa [hh]

set_option maxHeartbeats 850000 in
private theorem count_components_on_projection {ι : Type*} [Fintype ι]
    (f : Fin s → MvPolynomial τ k) (D : ℕ) (hD : ∀ i, (f i).totalDegree ≤ D)
    (p : ι ↪ Ideal (MvPolynomial τ k)) (hmin : ∀ i, p i ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (hh : ∀ i, (p i).height = s)
    (e : Fin s ⊕ Fin (Fintype.card τ-s) ≃ τ)
    (hind : ∀ i, letI := (hmin i).isPrime;
      AlgebraicIndependent k (residueCoordinates (p i) ∘ e ∘ Sum.inr)) :
    let N := s * (s * D - 1)
    Fintype.card ι ≤ ((s+N).choose N)^s := by
  classical
  intro N
  let r := Fintype.card τ - s
  let K := FractionRing (MvPolynomial (Fin r) k)
  let φ := coordinateFibreHom (k := k) (σ := Fin s) (r := r)
  let M := coordinateParameterSet (k := k) (σ := Fin s) (r := r)
  let E := renameEquiv k e
  let I := Ideal.span (Set.range f)
  let g (i : Fin s) := rename e.symm (f i)
  let J := Ideal.span (Set.range g)
  let q (i : ι) := (p i).map E.symm.toRingEquiv
  have hq (i : ι) : q i = (p i).comap E.toRingEquiv := Ideal.map_symm (f := E.toRingEquiv)
  have hJ : J = I.comap E.toRingEquiv := by
    rw [← Ideal.map_symm (f := E.toRingEquiv)]
    change _ = (Ideal.span (Set.range f)).map E.symm.toRingEquiv
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hqmin (i : ι) : q i ∈ J.minimalPrimes := by
    rw [hq, hJ]
    exact Ideal.minimalPrimes_comap_of_surjective E.surjective (hmin i)
  have hqdis (i : ι) : Disjoint (M : Set (MvPolynomial (Fin s ⊕ Fin r) k))
      (q i : Set (MvPolynomial (Fin s ⊕ Fin r) k)) := by
    let : (p i).IsPrime := (hmin i).isPrime
    let : (q i).IsPrime := (hqmin i).isPrime
    exact coordinateParameterSet_disjoint_of_independent (q i) (residue_projection_independent_of_rename (p i) e (hind i))
  have hqht (i : ι) : (q i).height = Nat.card (Fin s) := by
    rw [hq, E.toRingEquiv.height_comap, hh, Nat.card_fin]
  let : Algebra (MvPolynomial (Fin s ⊕ Fin r) k) (MvPolynomial (Fin s) K) := φ.toAlgebra
  let : IsLocalization M (MvPolynomial (Fin s) K) := coordinateFibre_isLocalization (k := k) (σ := Fin s) (r := r)
  have hc (i : ι) : ((q i).map φ).comap φ = q i :=
    IsLocalization.under_map_of_isPrime_disjoint M _ (hqmin i).isPrime (hqdis i)
  let qφ : ι ↪ Ideal (MvPolynomial (Fin s) K) := ⟨fun i ↦ (q i).map φ, by
    intro i j h
    apply p.injective
    have hp : q i = q j := (hc i).symm.trans ((congrArg (Ideal.comap φ) h).trans (hc j))
    apply Ideal.comap_injective_of_surjective E.toRingEquiv.toRingHom E.surjective
    exact (hq i).symm.trans (hp.trans (hq j))⟩
  have hcut : J.map φ = Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (g i))) := by
    change (Ideal.span (Set.range g)).map φ = _
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hlocal (i : ι) : (qφ i).IsMaximal ∧ qφ i ∈ (J.map φ).minimalPrimes := by
    obtain ⟨hm,hmin,_⟩ := coordinateFibre_isolated_with_original_length J (q i) (hqmin i) (hqht i) (hqdis i)
    exact ⟨hm,hmin⟩
  have hdeg (i : Fin s) : (parameterFibreEquation (K := K) (g i)).totalDegree ≤ s * D := by
    apply (totalDegree_parameterFibreEquation_le_sum_degreeOf (K := K) _).trans
    have hd' : (g i).totalDegree ≤ D := (totalDegree_rename_le _ _).trans (hD i)
    simpa using sum_le_sum (s := (univ : Finset (Fin s))) (fun j _ ↦
      (degreeOf_le_totalDegree (g i) (.inl j)).trans hd')
  have hz := card_isolated_minimalPrimes_le g (fun _ ↦ s * D) hdeg qφ
    (fun i ↦ (hlocal i).1) (fun i ↦ hcut ▸ (hlocal i).2)
  simpa [N] using hz

set_option maxHeartbeats 1000000 in
/-- The expected-height minimal primes of bounded-degree equations
are bounded uniformly by counting isolated fibres on coordinate projections. -/
theorem ncard_expectedHeight_minimalPrimes_le
    (f : Fin s → MvPolynomial τ k) (D : ℕ) (hD : ∀ i, (f i).totalDegree ≤ D) :
    let I := Ideal.span (Set.range f)
    let n := Fintype.card τ
    let N := s * (s * D - 1)
    {p : Ideal (MvPolynomial τ k) | p ∈ I.minimalPrimes ∧ p.height = s}.ncard ≤
      n ^ (s+(n-s)) * ((s+N).choose N)^s := by
  classical
  intro I n N
  let S : Set (Ideal (MvPolynomial τ k)) := {p | p ∈ I.minimalPrimes ∧ p.height = s}
  have hS : S.Finite := I.finite_minimalPrimes_of_isNoetherianRing.subset (fun _ h ↦ h.1)
  let := hS.fintype
  let E := Fin s ⊕ Fin (n-s) ≃ τ
  let : ∀ (p : S), p.val.IsPrime := fun p ↦ p.property.1.isPrime
  have hchoose (p : S) : ∃ e : E, AlgebraicIndependent k (residueCoordinates p.val ∘ e ∘ Sum.inr) :=
    choose_component_projection p.val p.property.2
  choose e he using hchoose
  have hpart (u : E) : Fintype.card {p : S // e p = u} ≤ ((s+N).choose N)^s := by
    let P := {p : S // e p = u}
    let inc : P ↪ Ideal (MvPolynomial τ k) :=
      (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    exact count_components_on_projection f D hD inc
      (fun p ↦ p.val.property.1) (fun p ↦ p.val.property.2) u
      (fun ⟨p, hp⟩ ↦ by
        change AlgebraicIndependent k (residueCoordinates p.val ∘ u ∘ Sum.inr)
        rw [← hp]
        exact he p)
  have hc : Fintype.card S = ∑ u : E, Fintype.card {p : S // e p = u} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv e).symm
  have hE : Fintype.card E ≤ n ^ (s+(n-s)) := by
    have hh := Fintype.card_le_of_injective (fun e : E ↦ (e : (Fin s ⊕ Fin (n-s)) → τ)) (fun _ _ h ↦ Equiv.ext (congrFun h))
    simpa [Fintype.card_fun, n] using hh
  have hcard : S.ncard = Fintype.card S := by simp [Set.ncard]
  change S.ncard ≤ _
  rw [hcard, hc]
  calc
    _ ≤ ∑ u : E, ((s+N).choose N)^s := sum_le_sum (fun u _ ↦ hpart u)
    _ = Fintype.card E * ((s+N).choose N)^s := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hE

end Projection

end GonalityDensity

#print axioms GonalityDensity.card_isolated_minimalPrimes_le
#print axioms GonalityDensity.ncard_expectedHeight_minimalPrimes_le
