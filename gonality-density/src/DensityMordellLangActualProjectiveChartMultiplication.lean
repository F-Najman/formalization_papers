import DensityMordellLangActualProjectionChartInput
import DensityMordellLangAffineChartCutNormalization
import DensityMordellLangSelectedChartMultiplicationLifts
import DensityMordellLangFullChartMultiplicationLifts

namespace GonalityDensity

open MvPolynomial Finset Matrix Height AdmissibleAbsValues HomogeneousLocalization
universe u

attribute [local instance] MvPolynomial.gradedAlgebra FractionRing.liftAlgebra

set_option maxHeartbeats 1300000 in
/-- Fixed degree and chart dimensions give uniform exact multiplication lifts
on the selected original normalized chart. The lifts depend arithmetically
only on the containing homogeneous equations, with no contribution from
coordinates of the point. -/
theorem exists_actualProjectiveChart_multiplication_lifts
    {k σ ι : Type u} [Field k] [NumberField k] [Fintype σ] [Fintype ι]
    [DecidableEq σ] [DecidableEq ι] {n : ℕ} (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) :
    ∃ (N E S : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
      (H : ℕ → Submodule k R) [GradedAlgebra H]
      (g : homogeneousSubmodule (Fin (n+1)) k →+*ᵍ H)
      (p : homogeneousSubmodule (Option (σ ⊕ Fin n)) k →+*ᵍ H)
      (hi : Function.Injective g) (hp : Function.Surjective p)
      (i : Fin (n+1)) (hpC : ∀ a : k, p (MvPolynomial.C a) = g (MvPolynomial.C a))
      (hzero : p (X none) = g (X i))
      (hsucc : ∀ j : Fin n, p (X (some (Sum.inr j))) = g (X (i.succAbove j)))
      (F : ι → MvPolynomial (Option (σ ⊕ Fin n)) k),
      (∀ a, (F a).IsHomogeneous (d a)) → (∀ a, p (F a) = 0) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun a ↦ MvPolynomial.aeval
          (fun v : Option (σ ⊕ Fin n) => v.elim (0 : MvPolynomial σ k)
            (Sum.elim X (fun _ => 0))) (F a)))).radical →
      let P := MvPolynomial (Fin n) k
      let A := projectionSourceChart g i 1
      let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
      letI : Algebra P A := ρ.toAlgebra
      letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  letI : SMul k A := (ρ.comp MvPolynomial.C).toAlgebra.toSMul
      let y := projectionChartComplementaryCoordinates H g p i
      let x : Option (σ ⊕ Fin n) → A := fun v ↦ projectionChartReadCone g i 1 (p (X v))
      let B := criticalLowMonomials σ N
      let u (j : B) : A := MvPolynomial.aeval y (monomial j.val 1)
      let V := Option (σ × B × B) × weightedAuxiliaryBox (fun _ : Fin n ↦ E)
      ∃ (j₀ : B) (δ : P) (M : Option (σ ⊕ Fin n) → Matrix B B P) (v : V → k),
        u j₀ = 1 ∧ δ ≠ 0 ∧
        (∀ l b, ρ δ * (x l * u b) = ∑ a, ρ (M l a b) * u a) ∧
        (∀ l a b t, (M l a b).degreeOf t ≤ E+1) ∧
        (∀ l a b, (M l a b).support.card ≤ S) ∧
        (∀ l a b t, (M l a b).coeff t = 0 ∨ ∃ e, (M l a b).coeff t = v e) ∧
        logHeightAff v ≤ C * (1+∑ a, (F a).logHeight) := by
  classical
  let S₀ : ℕ := 2 ^ (Fintype.card (σ ⊕ Fin n) * D)
  have hS₀ : 1 ≤ S₀ := Nat.one_le_pow _ _ (by decide)
  obtain ⟨N,E,C₀,C₁,hC₀,hC₁,hLift⟩ :=
    exists_uniform_selectedChart_multiplication_lifts (k := k) (σ := σ) (r := n) d D hd S₀ hS₀
  let S : ℕ := 2 ^ (n*(E+1))
  let C := C₀+C₁*S₀
  refine ⟨N,E,S,C,by dsimp [C]; positivity,?_⟩
  intro R _ _ _ H _ g p hi hp i hpC hzero hsucc F hF hFvan hCenter P A ρ y x B u V
  letI : Algebra P A := ρ.toAlgebra
  letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  letI : SMul k A := (ρ.comp MvPolynomial.C).toAlgebra.toSMul
  letI : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hGN : g (normalizedProjectionDenominator i (1:k)) ≠ 0 := by
    intro h
    apply X_ne_zero (R := k) i
    apply hi
    simpa [normalizedProjectionDenominator] using h
  letI : IsDomain A := isDomain_projectionSourceChart g i 1 hGN
  have hρi : Function.Injective ρ :=
    (projectiveChart_injective_of_graded_injective _ _ g hi _).comp
      (normalizedProjectiveTargetChartEquiv i 1 one_ne_zero).symm.injective
  letI : Module.IsTorsionFree P A := Module.isTorsionFree_iff_algebraMap_injective.mpr hρi
  let L := FractionRing A
  let e : A →ₐ[P] L := (Algebra.ofId A L).restrictScalars P
  let G (j : ι) := projectionDenominatorSpecialization 1 (F j)
  have hGD (j : ι) : (G j).totalDegree ≤ d j :=
    (totalDegree_projectionDenominatorSpecialization_one _).trans (hF j).totalDegree_le
  have hGS (j : ι) : (G j).support.card ≤ S₀ := by
    refine (card_support_le_two_pow (G j)).trans (Nat.pow_le_pow_right (by decide) ?_)
    calc
      _ ≤ ∑ _ : σ ⊕ Fin n, D := Finset.sum_le_sum (fun a _ =>
        (degreeOf_le_totalDegree _ _).trans ((hGD j).trans (hd j)))
      _ = _ := by simp
  obtain ⟨c,hc,hGD',hGS',hCentre',hH'⟩ := exists_normalized_affine_chart_cuts G d S₀ hGS
  let Q (j : ι) := c j • G j
  have hQh : logHeightAff (fun u : Σ j : ι, (Q j).support => (Q u.1).coeff u.2.val) ≤
      (S₀ : ℝ) * ∑ a, (F a).logHeight := by
    refine hH'.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ => logHeight_projectionDenominatorSpecialization_one (hF j)
  have hQcenter : Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
      (Ideal.span (Set.range (fun j => homogeneousProjectionCenterCut (homogeneousComponent (d j) (Q j))))).radical := by
    rw [show Ideal.span (Set.range (fun j => homogeneousProjectionCenterCut
      (homogeneousComponent (d j) (Q j)))) = _ from hCentre']
    change _ ≤ (Ideal.span (Set.range (fun j => homogeneousProjectionCenterCut
      (homogeneousComponent (d j) (projectionDenominatorSpecialization 1 (F j)))))).radical
    simp only [affine_chart_center_eq_cone_center (hF _)]
    exact hCenter
  obtain ⟨_,hGvan⟩ := projectionChart_generation_and_specialized_cuts H g p i hp hpC hzero hsucc
  have hQvan (j : ι) : MvPolynomial.aeval (Sum.elim y (fun t => ρ (X t))) (Q j) = 0 := by
    have hv : MvPolynomial.aeval (R := k) (Sum.elim y (fun t => ρ (X t))) (G j) = 0 :=
      (hGvan (F j)).trans (by rw [hFvan j, map_zero])
    rw [show Q j = MvPolynomial.C (c j) * G j from smul_eq_C_mul _ _, map_mul, hv, mul_zero]
  obtain ⟨δ,M,hδ,hMD,hMH,hM⟩ := hLift Q (fun j ↦ (hGD' j).trans (hGD j))
    (fun j ↦ by rw [hGS']; exact hGS j) hQcenter
  have hM' : ∀ l b, ρ δ * (y l * u b) = ∑ a, ρ (M l a b) * u a :=
    hM e (IsFractionRing.injective A L) y hQvan
  let v (a : V) := (a.1.elim δ (fun b ↦ M b.1 b.2.1 b.2.2)).coeff a.2.val
  have hv : logHeightAff v ≤ C₀+C₁*((S₀:ℝ)*∑ a, (F a).logHeight) :=
    (hMH (fun a : V ↦ a.2.val) (fun a ↦ a.1)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hQh hC₁) C₀)
  have hv' (T : P) (hT : ∀ t, T.degreeOf t ≤ E) (s : Fin n →₀ ℕ) :
      T.coeff s = 0 ∨ s ∈ weightedAuxiliaryBox (fun _ : Fin n ↦ E) := by
    by_cases hz : T.coeff s = 0
    · exact Or.inl hz
    · exact Or.inr ((mem_weightedAuxiliaryBox _ _).mpr fun t ↦
        (le_degreeOf_of_mem_support t (mem_support_iff.mpr hz)).trans (hT t))
  have hδv (s : Fin n →₀ ℕ) : δ.coeff s = 0 ∨ ∃ j, δ.coeff s = v j :=
    (hv' δ (fun t ↦ (hMD t).1) s).imp_right fun h ↦ ⟨(none,⟨s,h⟩),rfl⟩
  have hMv (l : σ) (a b : B) (s : Fin n →₀ ℕ) : (M l a b).coeff s = 0 ∨ ∃ j, (M l a b).coeff s = v j :=
    (hv' _ (fun t ↦ (hMD t).2 l a b) s).imp_right fun h ↦ ⟨(some (l,a,b),⟨s,h⟩),rfl⟩
  obtain ⟨T,hT,hTD,hTV⟩ := exists_fullChart_multiplication_lifts y u δ M hM' E hMD v hδv hMv
  have hX (l : Option (σ ⊕ Fin n)) : x l = l.elim (1 : A) (Sum.elim y (fun t ↦ ρ (X t))) := by
    cases l with
    | none =>
      change projectionChartReadCone g i 1 (p (X none)) = 1
      rw [hzero]
      simpa only [normalizedProjectionDenominator,inv_one,map_one,one_mul] using
        projectionChartReadCone_denominator g i (1:k)
    | some l =>
      cases l with
      | inl l => rfl
      | inr l =>
        change projectionChartReadCone g i 1 (p (X (some (Sum.inr l)))) = ρ (X l)
        rw [hsucc]
        exact (projectionChartCoordinateHom_X_eq_readCone g i 1 one_ne_zero l).symm
  let j₀ : B := ⟨0,(mem_criticalLowMonomials _ _).2 (by simp)⟩
  have hu₀ : u j₀ = 1 := by simp [u,j₀]
  refine ⟨j₀,δ,T,v,hu₀,hδ,fun l b ↦ ?_,hTD,?_,hTV,?_⟩
  · rw [hX]
    exact hT l b
  · intro l a b
    refine (card_support_le_two_pow _).trans (Nat.pow_le_pow_right (by decide) ?_)
    calc
      _ ≤ ∑ _ : Fin n, (E+1) := Finset.sum_le_sum (fun t _ ↦ hTD l a b t)
      _ = _ := by simp
  · refine hv.trans ?_
    have hFh : 0 ≤ ∑ a, (F a).logHeight := Finset.sum_nonneg (fun _ _ ↦ MvPolynomial.logHeight_nonneg _)
    dsimp [C]
    nlinarith [mul_nonneg hC₀ hFh, mul_nonneg hC₁ (show (0:ℝ) ≤ S₀ by positivity)]

end GonalityDensity

#print axioms GonalityDensity.exists_actualProjectiveChart_multiplication_lifts
