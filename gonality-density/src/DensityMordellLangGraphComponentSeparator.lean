import DensityMordellLangGraphCenter
import DensityMordellLangGraphComponentCorrespondence
import DensityMordellLangGraphSeparatorPullback
import DensityMordellLangUniformHomogeneousSelectedMinpoly
import DensityMordellLangOneBlockCutBounds
import DensityMordellLangPureComponentsDominateProjection

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

set_option maxHeartbeats 600000 in
/-- Uniform opposite-support equations in the actual linear projection of a
degree-prescribed homogeneous cone. Every full-dimensional prime of the old
cone can be tested using this one projection, with no restriction on
reducedness of the old cutting scheme. -/
theorem exists_uniform_graph_component_separator
    {k σ ι : Type*} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {r : ℕ}
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) :
    ∃ B C : ℕ, ∃ A₀ A₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧
      ∀ (F : ι → MvPolynomial σ k), (∀ i, (F i).IsHomogeneous (d i)) →
      ∀ M : Fin r → σ → ℕ,
      let I := Ideal.span (Set.range F)
      let l := projectionLinearForm (fun i j ↦ (M i j : k))
      let g := (Ideal.Quotient.mkₐ k I).comp (MvPolynomial.aeval l)
      g.toRingHom.Finite →
      ringKrullDim (MvPolynomial σ k ⧸ I) ≤ r →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤ (I ⊔ Ideal.span (Set.range l)).radical →
      ∀ S : ℕ, 1 ≤ S → (∀ i, (projectionGraphCuts F l i).support.card ≤ S) →
      let H := Height.logHeightAff (fun u :
        Σ i : ι ⊕ Fin r, (projectionGraphCuts F l i).support ↦ (projectionGraphCuts F l u.1).coeff u.2.val)
      ∃ c : σ → ℕ, (∑ j, c j) ≤ B ∧
        ∀ (p : Ideal (MvPolynomial σ k)) [p.IsPrime],
          I ≤ p → ringKrullDim (MvPolynomial σ k ⧸ p) = r →
          ∃ P : MvPolynomial (Fin (r+1)) k, P ≠ 0 ∧ P.totalDegree ≤ C ∧
            P.logHeight ≤ A₀ + A₁ * (totalWeight k * Real.log S + H) ∧
            ∀ (q : Ideal (MvPolynomial σ k)) [q.IsPrime],
              I ≤ q → ringKrullDim (MvPolynomial σ k ⧸ q) = r →
              (projectionPullback (Fin.cases (fun j ↦ (c j : k)) (fun i j ↦ (M i j : k))) P ∈ q ↔ q = p) := by
  classical
  let d' : ι ⊕ Fin r → ℕ := Sum.elim d (fun _ ↦ 1)
  let D' := max D 1
  have hd' (i : ι ⊕ Fin r) : d' i ≤ D' := by
    cases i with
    | inl i => exact (hd i).trans (le_max_left _ _)
    | inr i => exact le_max_right _ _
  obtain ⟨N,hN⟩ := exists_uniform_homogeneous_selected_minimal_polynomial (k := k) (σ := σ) (r := r) d' D' hd'
  let b := Fintype.card (criticalLowMonomials σ N)
  let top := (Fintype.card σ).multichoose (N+1)
  let m := top + (criticalLowMonomials σ N).card
  let e := top * D'
  let B := max 1 (b ^ 2)
  let C := b + ∑ _ : Fin r, b * e
  let S' := 2 * ∏ _ : Fin r, (e+1)
  let A₀ := b * (totalWeight k * Real.log B + totalWeight k * Real.log m.factorial) +
    totalWeight k * (Real.log b.factorial + b * (Real.log S' + Real.log 2)) +
    Module.finrank ℚ k * (2 * C : ℕ) * Real.log 2
  let A₁ : ℝ := b * m
  have hS' : 1 ≤ S' := by unfold S'; have h : 1 ≤ ∏ _ : Fin r, (e+1) := one_le_prod' (fun _ _ ↦ by omega); omega
  have hA₀ : 0 ≤ A₀ := by
    unfold A₀
    positivity
  refine ⟨B,C,A₀,A₁,hA₀,by positivity,?_⟩
  intro F hF M I l g hfin hdim hc S hS hs H
  have hl (j : Fin r) : (l j).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro a _
    exact (isHomogeneous_X k a).C_mul _
  have hCenter : Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
      (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (projectionGraphCuts F l i)))).radical := by
    rwa [projectionGraphCut_center]
  obtain ⟨c,hc,hG⟩ := hN (projectionGraphCuts F l) (projectionGraphCuts_homogeneous F l d hF hl) hCenter S hS hs
  refine ⟨c,hc,?_⟩
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  let J := Ideal.span (Set.range (fun j ↦ parameterFibreEquation (K := K) (projectionGraphCuts F l j)))
  let V := MvPolynomial σ K ⧸ J
  letI : Module.Finite K V := moduleFinite_projectionGraphCuts F l hdim
  have hRingDim : ringKrullDim R = r := by
    dsimp [R]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  letI : FiniteRingKrullDim R := FiniteRingKrullDim.of_ringKrullDim_eq_natCast hRingDim
  have hDom (p : Ideal (MvPolynomial σ k)) [p.IsPrime] (hp : I ≤ p)
      (hpdim : ringKrullDim (MvPolynomial σ k ⧸ p) = r) :=
    exists_graph_generic_component F l p hp (by
      let f := (Ideal.Quotient.factor hp).comp g.toRingHom
      have hF : f.Finite := (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hp)).comp hfin
      exact RingHom.injective_of_isIntegral_of_ringKrullDim_le f hF.to_isIntegral (by rw [hRingDim,hpdim]))
  intro p _ hp hpdim
  obtain ⟨p',hp'⟩ := hDom p hp hpdim
  obtain ⟨P,hP,hP0,hPs,hPH,hTest⟩ := hG p'
  have hD : P.totalDegree ≤ C :=
    (totalDegree_le_sum_coordinate_degrees P).trans (by
      rw [Fin.sum_univ_succ]
      exact Nat.add_le_add hP0 (Finset.sum_le_sum (fun j _ ↦ hPs j)))
  refine ⟨P,hP,hD,hPH.trans_eq ?_,?_⟩
  · dsimp [A₀,A₁,C,H,b,top,m,e,B,S']
    push_cast
    ring
  · exact fun q [hqprime : q.IsPrime] hq hqdim ↦ by
      obtain ⟨q',hq'⟩ := hDom q hq hqdim
      let T := projectionPullback (Fin.cases (fun j ↦ (c j : k)) (fun i j ↦ (M i j : k))) P
      have hT := graph_generic_separator_eval_eq_pullback F (fun i j ↦ (M i j : k)) c P
      change T ∈ q ↔ _
      have ht (a : MaximalSpectrum V) :
          Ideal.Quotient.mk J (MvPolynomial.map (algebraMap k K) T) ∈ a.asIdeal ↔ a = p' := by
        rw [hT, ← Ideal.Quotient.eq_zero_iff_mem]
        exact hTest a
      constructor
      · intro hmem
        have he := (ht q').mp ((hq' T).mpr hmem)
        apply Ideal.ext
        intro A
        rw [← hq' A, ← hp' A, he]
      · intro he
        rw [he]
        exact (hp' T).mp ((ht p').mpr rfl)
  

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_graph_component_separator
