import DensityMordellLangActualProjectionChartInput
import DensityMordellLangAffineChartCutNormalization
import DensityMordellLangSelectedChartJetsFromCuts

/-! # Uniform jets or a derivative equation on the actual projective chart -/

namespace GonalityDensity

open MvPolynomial Height HomogeneousLocalization
open scoped BigOperators

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Bounded projective cuts, after the chosen linear coordinate change, give
the actual selected projective chart either a proper derivative cut through
the rational point or a uniformly bounded formally étale Taylor expansion.
The height terms are invariant under individual rescalings of the original
projective cuts and of the projective coordinates of the point. -/
theorem exists_actualProjectiveChart_cut_or_uniform_jets
    {k σ ι : Type u} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {n : ℕ}
    (d₀ : ι → ℕ) (D : ℕ) (hd₀ : ∀ i, d₀ i ≤ D) :
    ∃ B : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
      (H : ℕ → Submodule k R) [GradedAlgebra H]
      (g : homogeneousSubmodule (Fin (n+1)) k →+*ᵍ H)
      (p : homogeneousSubmodule (Option (σ ⊕ Fin n)) k →+*ᵍ H)
      (hg : g.toRingHom.Finite) (hi : Function.Injective g) (hp : Function.Surjective p)
      (i : Fin (n+1)) (hpC : ∀ a : k, p (MvPolynomial.C a) = g (MvPolynomial.C a))
      (hzero : p (X none) = g (X i))
      (hsucc : ∀ j : Fin n, p (X (some (Sum.inr j))) = g (X (i.succAbove j)))
      (eval : R →+* k) (hconst : ∀ a : k, eval (g (MvPolynomial.C a)) = a)
      (hu : IsUnit (eval (g (normalizedProjectionDenominator i 1))))
      (F : ι → MvPolynomial (Option (σ ⊕ Fin n)) k),
      (∀ a, (F a).IsHomogeneous (d₀ a)) → (∀ a, p (F a) = 0) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun a ↦ MvPolynomial.aeval
          (fun v : Option (σ ⊕ Fin n) => v.elim (0 : MvPolynomial σ k)
            (Sum.elim X (fun _ => 0))) (F a)))).radical →
      let hCut := ∑ a, (F a).logHeight
      let hPoint := Height.logHeight (fun v : Option (σ ⊕ Fin n) => eval (p (X v)))
      let A := projectionSourceChart g i 1
      let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
      letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
      letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
      let y := projectionChartComplementaryCoordinates H g p i
      let φ := projectionChartPointAlgHom g i 1 one_ne_zero eval hconst hu
      ∃ P : σ → MvPolynomial (Option (Fin n)) k,
        (∀ j, (P j).totalDegree ≤ B) ∧
        (∀ j, MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (y j)
          (etaleCoordinate (k := k))) (P j) = 0) ∧
        let δ (j : σ) := MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (y j)
          (etaleCoordinate (k := k))) (pderiv none (P j))
        (∀ j, δ j ≠ 0) ∧
        ((∃ j, (pderiv none (P j)).totalDegree ≤ B ∧
            (pderiv none (P j)).logHeight ≤ C * (1+hCut) ∧
            φ (δ j) = 0) ∨
          (Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.Away (∏ j, δ j)) ∧
            (∀ j, φ (δ j) ≠ 0) ∧
            ∃ τ : A →ₐ[k] MvPowerSeries (Fin n) k,
              (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
              (∀ j : Fin n, τ (etaleCoordinate (k := k) j) =
                MvPowerSeries.C (φ (etaleCoordinate (k := k) j)) + MvPowerSeries.X j) ∧
              logHeightAff (etaleJetHeightInput φ y P) ≤ C * (1+hCut+hPoint))) := by
  classical
  let S : ℕ := 2 ^ (Fintype.card (σ ⊕ Fin n) * D)
  have hS : 1 ≤ S := Nat.one_le_pow _ _ (by decide)
  obtain ⟨B,C₀,C₁,C,hC₀,hC₁,hC,hJet⟩ :=
    exists_selectedChart_cut_or_uniform_jets_of_affine_cuts
      (k := k) (σ := σ) (n := n) d₀ D hd₀ S hS
  let E : ℝ := (2 ^ (Fintype.card (Option (Fin n)) * B) : ℕ)
  let A₀ : ℝ := Module.finrank ℚ k * (2 * ((n+1) * B) : ℕ) * Real.log 2 +
    totalWeight k * Real.log (B+1)
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    exact add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [show (0:ℝ) ≤ B by positivity])))
  let A₁ : ℝ := C₀ + C₁ * S + A₀
  let A₂ : ℝ := 1 + S + Fintype.card (σ ⊕ Fin n)
  let C' := E * A₁ + C * A₂
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  refine ⟨B,C',by dsimp [C']; positivity,?_⟩
  intro R _ _ _ H _ g p hg hi hp i hpC hzero hsucc eval hconst hu F hF hFvan hCenter
    hCut hPoint A ρ y φ
  letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
  letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  letI : SMul k A := (ρ.comp MvPolynomial.C).toAlgebra.toSMul
  letI : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsDomain A := isDomain_projectionSourceChart g i 1
    (fun h => hu.ne_zero (by rw [h,map_zero]))
  obtain ⟨hρf,hρi⟩ := projectionChartCoordinateHom_finite_injective g hg hi i 1 one_ne_zero
  let : Module.Finite (MvPolynomial (Fin n) k) A := by
    rw [← RingHom.finite_algebraMap]
    exact hρf
  let : FaithfulSMul (MvPolynomial (Fin n) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hρi
  let G (j : ι) := projectionDenominatorSpecialization 1 (F j)
  have hGD (j : ι) : (G j).totalDegree ≤ d₀ j :=
    (totalDegree_projectionDenominatorSpecialization_one _).trans (hF j).totalDegree_le
  have hGS (j : ι) : (G j).support.card ≤ S := by
    refine (card_support_le_two_pow (G j)).trans (Nat.pow_le_pow_right (by decide) ?_)
    calc
      _ ≤ ∑ _ : σ ⊕ Fin n, D := Finset.sum_le_sum (fun a _ =>
        (degreeOf_le_totalDegree _ _).trans ((hGD j).trans (hd₀ j)))
      _ = _ := by simp
  obtain ⟨c,hc,hGD',hGS',hCentre',hH'⟩ := exists_normalized_affine_chart_cuts G d₀ S hGS
  let Q (j : ι) := c j • G j
  have hQh : logHeightAff (fun u : Σ j : ι, (Q j).support => (Q u.1).coeff u.2.val) ≤
      (S : ℝ) * hCut := by
    refine hH'.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      logHeight_projectionDenominatorSpecialization_one (hF j)
  have hQcenter : Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
      (Ideal.span (Set.range (fun j => homogeneousProjectionCenterCut (homogeneousComponent (d₀ j) (Q j))))).radical := by
    rw [show Ideal.span (Set.range (fun j => homogeneousProjectionCenterCut
      (homogeneousComponent (d₀ j) (Q j)))) = _ from hCentre']
    change _ ≤ (Ideal.span (Set.range (fun j => homogeneousProjectionCenterCut
      (homogeneousComponent (d₀ j) (projectionDenominatorSpecialization 1 (F j)))))).radical
    simp only [affine_chart_center_eq_cone_center (hF _)]
    exact hCenter
  obtain ⟨hy,hGvan⟩ := projectionChart_generation_and_specialized_cuts H g p i hp hpC hzero hsucc
  have hQvan (j : ι) : MvPolynomial.aeval (Sum.elim y (fun t => ρ (X t))) (Q j) = 0 := by
    have hv : MvPolynomial.aeval (R := k) (Sum.elim y (fun t => ρ (X t))) (G j) = 0 :=
      (hGvan (F j)).trans (by rw [hFvan j, map_zero])
    rw [show Q j = MvPolynomial.C (c j) * G j from smul_eq_C_mul _ _, map_mul, hv, mul_zero]
  obtain ⟨P,hPdeg,_,hPvan,hPder,hAlt⟩ :=
    hJet Q (fun j => (hGD' j).trans (hGD j)) hQcenter
      (fun j => by rw [hGS']; exact hGS j) φ y hy hQvan
  refine ⟨P,hPdeg,hPvan,hPder,?_⟩
  have hhCut : 0 ≤ hCut := Finset.sum_nonneg fun j _ => MvPolynomial.logHeight_nonneg _
  have hhPoint : 0 ≤ hPoint := Height.logHeight_nonneg _
  rcases hAlt with ⟨j,hjDeg,hjH,_,hj⟩ | ⟨hEt,hGood,τ,hτ,hX,hJetH⟩
  · refine Or.inl ⟨j,hjDeg,hjH.trans ?_,?_⟩
    · have hE : 0 ≤ E := by dsimp [E]; positivity
      have hA₁' : C₀ + C₁ * ((S : ℝ)*hCut) + A₀ ≤ A₁*(1+hCut) := by
        dsimp only [A₁]
        nlinarith [mul_nonneg hC₀ hhCut, mul_nonneg hA₀ hhCut]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (show 0 ≤ C*A₂ by positivity)) (by linarith))
      have hb := mul_le_mul_of_nonneg_left hQh hC₁
      have hx : C₀ + C₁ * logHeightAff (fun u : Σ j : ι, (Q j).support =>
          (Q u.1).coeff u.2.val) + A₀ ≤ A₁*(1+hCut) := by linarith
      have hh := mul_le_mul_of_nonneg_left hx hE
      dsimp only [A₀, E] at hh ⊢
      linarith only [mul_assoc E A₁ (1+hCut), hh]
    · exact hj (Ideal.subset_span (Set.mem_singleton _))
  · refine Or.inr ⟨hEt,hGood,τ,hτ,hX,hJetH.trans ?_⟩
    have hpt := projectionChart_center_height_le H g p i hzero hsucc eval hconst hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (show 0 ≤ E*A₁ by positivity)) (by linarith))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    dsimp only [A₂]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ S by positivity) hhPoint,
      mul_nonneg (show (0 : ℝ) ≤ Fintype.card (σ ⊕ Fin n) by positivity) hhCut]

#print axioms exists_actualProjectiveChart_cut_or_uniform_jets

end GonalityDensity
