import DensityMordellLangAffineLineProductHeight
import DensityMordellLangOriginalIsolatedProjection
import DensityMordellLangProjectedResidueEquation

/-! # Heights of isolated rational points of an affine square system -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial

variable {k : Type*} [Field k] [NumberField k] {s : ℕ}

omit [NumberField k] in
set_option backward.isDefEq.respectTransparency false in
private theorem isolated_coordinate_equation_of_charpoly {r : ℕ}
    (p : Ideal (MvPolynomial (Fin s ⊕ Fin r) k)) [p.IsPrime]
    (hi : AlgebraicIndependent k (residueCoordinates p ∘ Sum.inr))
    (I : Ideal (MvPolynomial (Fin s) (FractionRing (MvPolynomial (Fin r) k))))
    (v : Fin s) (F : MvPolynomial (Fin (r+1)) k)
    (h : let K₀ := FractionRing (MvPolynomial (Fin r) k)
      let R := MvPolynomial (Fin s) K₀
      let q := p.map coordinateFibreHom
      ∃ hq : q.IsMaximal, letI := hq
        let B := localCutQuotient q I
        ∃ (hf : Module.Finite K₀ B) (hl : IsLocalRing B), letI := hf; letI := hl
          (Algebra.lmul K₀ B (algebraMap R B (X v))).charpoly ∣ normVariableMap (K := K₀) F) :
    rename (projectionCoordinateList v) F ∈ p := by
  let K₀ := FractionRing (MvPolynomial (Fin r) k)
  let R := MvPolynomial (Fin s) K₀
  let φ := coordinateFibreHom (k := k) (σ := Fin s) (r := r)
  let q := p.map φ
  obtain ⟨hq,hfin,hloc,hχ⟩ := h
  let B := localCutQuotient q I
  let z := algebraMap R B (X v)
  change (Algebra.lmul K₀ B z).charpoly ∣ normVariableMap (K := K₀) F at hχ
  have hz : Polynomial.aeval z (normVariableMap (K := K₀) F) = 0 := by
    have hh := map_dvd (Polynomial.aeval (R := K₀) z) hχ
    exact zero_dvd_iff.mp (by simpa only [Algebra.aeval_self_charpoly_lmul] using hh)
  let η := localCutResidueMap (K := K₀) q I
  have hr : Polynomial.aeval (η (X v)) (normVariableMap (K := K₀) F) = 0 := by
    change Polynomial.aeval ((Ideal.Quotient.mkₐ K₀ (IsLocalRing.maximalIdeal B)) z) _ = 0
    exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K₀ (IsLocalRing.maximalIdeal B)) z _).trans
      (by rw [hz, map_zero])
  let := φ.toAlgebra
  have := coordinateFibre_isLocalization (k := k) (σ := Fin s) (r := r)
  have hc : q.comap φ = p := IsLocalization.under_map_of_isPrime_disjoint coordinateParameterSet R
    inferInstance (coordinateParameterSet_disjoint_of_independent p hi)
  rw [← hc,Ideal.mem_comap]
  change coordinateFibreHom _ ∈ q
  rw [← ker_localCutResidueMap (K := K₀) q I, RingHom.mem_ker, coordinateFibreHom_projection]
  exact (Polynomial.aeval_algHom_apply η (X v : R) (normVariableMap (K := K₀) F)).symm.trans hr

set_option backward.isDefEq.respectTransparency false in
/-- An isolated rational point of an affine square cut has coordinate height
bounded by the heights of the actual equations, even when there are other
positive-dimensional components. The numerical constants are independent
of both the point and the coefficients. -/
theorem exists_height_bound_for_isolated_affine_point (k : Type*) [Field k] [NumberField k]
    (s D : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : Fin s → MvPolynomial (Fin s) k) (H : ℝ),
      (∀ i, (f i).totalDegree ≤ D) → (∀ i, (f i).logHeight ≤ H) →
      ∀ (y : Fin s → k), coordinateEvaluationPrime (k := k) y ∈ (Ideal.span (Set.range f)).minimalPrimes →
        ∀ v, logHeight₁ (y v) ≤ B*(H+1) := by
  classical
  let n := ∑ _ : Fin s, (s*D - 1)
  let c₁ := s.multichoose (n+1)
  let c₀ := (s+n).choose n
  let M := (s+D).choose D
  let T : ℝ := totalWeight k
  let d : ℝ := Module.finrank ℚ k
  let U := (c₁:ℝ)*T*(Real.log 3+Real.log (2*(M:ℝ)+1)) + (c₀:ℝ)*(T+d)*Real.log 2
  have hlog : 0 ≤ Real.log (2*(M:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hU : 0 ≤ U := by dsimp [U,T,d]; positivity
  refine ⟨c₁+U,by positivity,?_⟩
  intro f H hdeg hH y hp v
  let e := Equiv.sumEmpty (Fin s) (Fin 0)
  let E := (renameEquiv k e.symm).toRingEquiv
  let p := coordinateEvaluationPrime (k := k) y
  let p' := p.map E
  let g (i : Fin s) := rename e.symm (f i)
  have hk : RingHom.ker E.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp E.injective
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective (MvPolynomial.aeval (R := k) y)
    (fun z ↦ ⟨MvPolynomial.C z, by simp⟩)
  let : p'.IsPrime := Ideal.map_isPrime_of_surjective (f := E.toRingHom) E.surjective (by rw [hk]; exact bot_le)
  have hheight : p'.height = s := (E.height_map p).trans (by simp [MvPolynomial.height_eq_natCard_of_isMaximal p])
  have hi : AlgebraicIndependent k (residueCoordinates p' ∘ (Sum.inr : Fin 0 → Fin s ⊕ Fin 0)) :=
    algebraicIndependent_empty_type
  have hmin : p' ∈ (Ideal.span (Set.range g)).minimalPrimes := by
    have hh : Ideal.span (Set.range g) = (Ideal.span (Set.range f)).map E.toRingHom := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [hh, Ideal.minimalPrimes_map_of_surjective (f := E.toRingHom) E.surjective,hk,sup_bot_eq]
    exact ⟨p,hp,rfl⟩
  let K₀ := FractionRing (MvPolynomial (Fin 0) k)
  have hdg (i : Fin s) : (parameterFibreEquation (K := K₀) (g i)).totalDegree ≤ s*D := by
    apply (totalDegree_parameterFibreEquation_le_sum_degreeOf _).trans
    simpa using sum_le_sum (s := (univ : Finset (Fin s))) (fun j _ ↦
      (degreeOf_le_totalDegree (g i) (.inl j)).trans ((totalDegree_rename_le _ _).trans (hdeg i)))
  have hsupp (i : Fin s) : (g i).support.card ≤ M := by
    have hh := card_le_choose_of_fibreDegreePool D (Function.Embedding.subtype (· ∈ (f i).support))
      (fun a ↦ (le_totalDegree a.property).trans (hdeg i))
    simpa [g,M,Fintype.card_fin, support_rename_of_injective e.symm.injective,
      card_image_of_injective _ (Finsupp.mapDomain_injective e.symm.injective)] using hh
  have hw (i : Fin s) (w : Fin (0+1) → ℕ) :
      (g i).weightedTotalDegree (Sum.elim (0 : Fin s → ℕ) (w ∘ Fin.succ)) ≤ 0 := by
    have hh : Sum.elim (0 : Fin s → ℕ) (w ∘ Fin.succ) = 0 := by
      funext j
      cases j with
      | inl a => rfl
      | inr j => exact j.elim0
    rw [hh]
    apply Finset.sup_le
    intro a _
    simp [Finsupp.weight_apply]
  obtain ⟨hq,hfin,hloc,F,hF,_,hχ,hfd,hfh⟩ :=
    isolated_projection_from_original_cuts g p' hmin hheight hi v (fun _ ↦ s*D) hdg H M
      (fun i ↦ (MvPolynomial.logHeight_rename _ e.symm.injective).le.trans (hH i)) hsupp (fun _ ↦ 0) hw
  have hm := isolated_coordinate_equation_of_charpoly p' hi _ v F ⟨hq,hfin,hloc,hχ⟩
  have hc : p'.comap E = p := Ideal.comap_map_of_bijective E E.bijective
  have he (i : Fin 1) : e.symm v = projectionCoordinateList (r := 0) v i := by
    have heq : i = 0 := Subsingleton.elim _ _
    subst i; rfl
  have hh : MvPolynomial.aeval (fun _ : Fin 1 ↦ y v) F = 0 := by
    have hm' : rename (fun _ : Fin 1 ↦ v) F ∈ p := by
      rw [← hc,Ideal.mem_comap]
      change rename e.symm (rename (fun _ : Fin 1 ↦ v) F) ∈ p'
      rw [rename_rename, show (e.symm ∘ fun _ : Fin 1 ↦ v) = projectionCoordinateList v from funext he]
      exact hm
    change MvPolynomial.aeval y _ = 0 at hm'
    rwa [MvPolynomial.aeval_rename] at hm'
  have hfdeg : F.totalDegree ≤ c₀ := by simpa [weightedTotalDegree_one,n,c₀] using hfd 1
  let : Unique (Fin 1) := ⟨⟨0⟩,fun i ↦ Subsingleton.elim _ _⟩
  have hr := affine_line_root_height F hF (fun _ ↦ y v) hh
  have hnn := (f v).logHeight_nonneg.trans (hH v)
  change logHeight₁ (y v) ≤ _
  calc logHeight₁ (y v) ≤ F.logHeight + d*F.totalDegree*Real.log 2 := hr
       _ ≤ (c₁*(H+T*(Real.log 3+Real.log (2*M+1))) + c₀*T*Real.log 2) +
              d*c₀*Real.log 2 := by gcongr
       _ = (c₁:ℝ)*H+U := by dsimp [U]; ring
       _ ≤ (c₁+U)*(H+1) := by nlinarith only [hU, mul_nonneg hU hnn, (Nat.cast_nonneg c₁ : (0:ℝ) ≤ c₁)]

end GonalityDensity

#print axioms GonalityDensity.exists_height_bound_for_isolated_affine_point
