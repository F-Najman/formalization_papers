import DensityMordellLangSelectedGenericImplicit
import DensityMordellLangSelectedImplicitEtale
import DensityMordellLangUniformSelectedJetInput
import DensityMordellLangEtaleFormalExpansion
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The uniform jet or proper derivative-cut alternative on a selected chart -/

namespace GonalityDensity

open MvPolynomial Height

/-- An evaluated implicit relation in the chart is the corresponding
univariate relation over the actual polynomial projection ring. -/
theorem selectedChart_eval_optionEquivLeft
    {k A σ : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    (y : A) (P : MvPolynomial (Option σ) k) :
    MvPolynomial.aeval (fun v : Option σ => v.elim y (etaleCoordinate (k := k))) P =
      Polynomial.aeval y (MvPolynomial.optionEquivLeft k σ P) := by
  rw [optionEquivLeft_aeval, Polynomial.aeval_def]
  have h : MvPolynomial.aeval (R := k) (etaleCoordinate (k := k) : σ → A) =
      IsScalarTower.toAlgHom k (MvPolynomial σ k) A := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  rw [h]
  rfl

/-- An étale expansion on a principal neighbourhood of a chosen affine chart
point gives a Taylor map on the original chart, with its actual coordinates. -/
theorem exists_selectedChart_expansion_of_etale_away
    {k A σ : Type*} [Field k] [CommRing A] [Finite σ] [Algebra k A]
    [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    (φ : A →ₐ[k] k) (s : A) (hs : φ s ≠ 0)
    [Algebra.FormallyEtale (MvPolynomial σ k) (Localization.Away s)] :
    ∃ τ : A →ₐ[k] MvPowerSeries σ k,
      (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
      (∀ i : σ, τ (etaleCoordinate (k := k) i) =
        MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i) := by
  let B := Localization.Away s
  let g := IsScalarTower.toAlgHom k A B
  have hunit (v : Submonoid.powers s) : IsUnit (φ v) := by
    obtain ⟨_, j, rfl⟩ := v
    simpa only [Subtype.coe_mk, map_pow] using (isUnit_iff_ne_zero.mpr hs).pow j
  let φ' : B →ₐ[k] k := IsLocalization.liftAlgHom hunit
  have hφ (a : A) : φ' (g a) = φ a := IsLocalization.lift_eq _ _
  obtain ⟨τ, hτ, hX⟩ := exists_etaleFormalExpansion (σ := σ) φ'
  refine ⟨τ.comp g, fun a => (hτ (g a)).trans (hφ a), ?_⟩
  intro i
  have hg : g (etaleCoordinate (k := k) i) = etaleCoordinate (k := k) i := by
    exact (IsScalarTower.algebraMap_apply (MvPolynomial σ k) A B (X i)).symm
  have hcenter : φ' (etaleCoordinate (k := k) i) = φ (etaleCoordinate (k := k) i) :=
    hg ▸ hφ (etaleCoordinate (k := k) i)
  change τ (g (etaleCoordinate (k := k) i)) = _
  rw [hg, hX, hcenter]

/-- On a finite dominant integral chart, bounded generic implicit relations
give either a proper derivative cut through the point or an actual formally
étale expansion with uniform input height. The ambient cutting scheme is
allowed to be nonreduced and to have other components through the point. -/
theorem exists_selectedChart_cut_or_uniform_jets
    {k η : Type*} [Field k] [NumberField k] [Fintype η] (n D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A L : Type*} [CommRing A] [IsDomain A] [Algebra k A]
      [Algebra (MvPolynomial (Fin n) k) A] [IsScalarTower k (MvPolynomial (Fin n) k) A]
      [Module.Finite (MvPolynomial (Fin n) k) A] [FaithfulSMul (MvPolynomial (Fin n) k) A]
      [Field L] [Algebra k L] [Algebra (MvPolynomial (Fin n) k) L]
      [Algebra (FractionRing (MvPolynomial (Fin n) k)) L]
      [IsScalarTower k (MvPolynomial (Fin n) k) L]
      [IsScalarTower (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) L],
    ∀ (e : A →ₐ[MvPolynomial (Fin n) k] L), Function.Injective e →
    ∀ (φ : A →ₐ[k] k) (y : η → A), Algebra.adjoin (MvPolynomial (Fin n) k) (Set.range y) = ⊤ →
    ∀ (W : η → MvPolynomial (Fin (n+1)) k) (H : ℝ), 0 ≤ H →
      (∀ j, W j ≠ 0) → (∀ j, (W j).totalDegree ≤ D) → (∀ j, (W j).logHeight ≤ H) →
      (∀ j, IsIntegral (FractionRing (MvPolynomial (Fin n) k)) (e (y j))) →
      (∀ j, Polynomial.aeval (e (y j))
        (normVariableMap (K := FractionRing (MvPolynomial (Fin n) k)) (W j)) = 0) →
    ∃ P : η → MvPolynomial (Option (Fin n)) k,
      (∀ j, (P j).totalDegree ≤ D) ∧
      (∀ j m, Height.logHeight₁ ((P j).coeff m) ≤ H +
        Module.finrank ℚ k * (2 * ((n+1) * D) : ℕ) * Real.log 2) ∧
      (∀ j, MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (y j)
        (etaleCoordinate (k := k))) (P j) = 0) ∧
      let d (j : η) := MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (y j)
        (etaleCoordinate (k := k))) (pderiv none (P j))
      (∀ j, d j ≠ 0) ∧
      ((∃ j, (pderiv none (P j)).totalDegree ≤ D ∧
        (pderiv none (P j)).logHeight ≤ (2 ^ (Fintype.card (Option (Fin n)) * D) : ℕ) *
          (H + Module.finrank ℚ k * (2 * ((n+1) * D) : ℕ) * Real.log 2 +
            totalWeight k * Real.log (D+1)) ∧ Ideal.span {d j} ≠ ⊥ ∧
        Ideal.span {d j} ≤ RingHom.ker φ.toRingHom) ∨
      (Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.Away (∏ j, d j)) ∧
      (∀ j, φ (d j) ≠ 0) ∧
      ∃ τ : A →ₐ[k] MvPowerSeries (Fin n) k,
        (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
        (∀ i : Fin n, τ (etaleCoordinate (k := k) i) =
          MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i) ∧
        logHeightAff (etaleJetHeightInput φ y P) ≤ C * (1 + H +
          logHeightAff (fun j : η ⊕ Fin n => j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k)))))) := by
  classical
  let B : ℝ := Module.finrank ℚ k * (2 * ((n+1) * D) : ℕ) * Real.log 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C₀, hC₀, hC⟩ := exists_uniform_etaleJetHeightInput_le_linear
    (k := k) (σ := Fin n) (η := η) D
  refine ⟨C₀ * (1+B), by positivity, ?_⟩
  intro A L _ _ _ _ _ _ _ _ _ _ _ _ _ e he φ y hy W H hH hW hD hHeight hInt hVan
  choose P hPD hPc hP using fun j => exists_selectedChart_normalized_implicit_equation
    e he (y j) (hInt j) (W j) (hW j) (hVan j)
  have hPD' (j : η) : (P j).totalDegree ≤ D := (hPD j).trans (hD j)
  have hPh (j : η) (m : Option (Fin n) →₀ ℕ) : Height.logHeight₁ ((P j).coeff m) ≤ H + B := by
    refine (hPc j m).trans (add_le_add (hHeight j) ?_)
    have hd : (∑ i, (W j).degreeOf i) ≤ (n+1) * D := calc
      _ ≤ ∑ _ : Fin (n+1), D := Finset.sum_le_sum (fun i _ =>
        (degreeOf_le_totalDegree _ _).trans (hD j))
      _ = _ := by simp
    dsimp [B]
    gcongr
  refine ⟨P, hPD', hPh, fun j => (hP j).1, ?_⟩
  intro d
  have hder (j : η) : d j ≠ 0 := (hP j).2
  refine ⟨hder, ?_⟩
  by_cases hbad : ∃ j, φ (d j) = 0
  · obtain ⟨j, hj⟩ := hbad
    refine Or.inl ⟨j, (totalDegree_pderiv_le _ _).trans ((Nat.sub_le _ _).trans (hPD' j)),
      logHeight_pderiv_le_uniform (P j) none D (H+B) (add_nonneg hH hB) (hPD' j) (hPh j),
      ?_, Ideal.span_le.mpr ?_⟩
    · intro he
      have hh : d j ∈ (Ideal.span {d j} : Ideal A) := Ideal.subset_span (Set.mem_singleton (d j))
      rw [he] at hh
      exact hder j (Ideal.mem_bot.mp hh)
    · rintro a rfl
      exact hj
  · have hgood (j : η) : φ (d j) ≠ 0 := fun h => hbad ⟨j,h⟩
    let P₀ (j : η) := MvPolynomial.optionEquivLeft k (Fin n) (P j)
    have hP₀ (j : η) : Polynomial.aeval (y j) (P₀ j) = 0 := by
      rw [← selectedChart_eval_optionEquivLeft]
      exact (hP j).1
    have hder' (j : η) : d j = Polynomial.aeval (y j) (P₀ j).derivative := by
      dsimp only [d, P₀]
      rw [selectedChart_eval_optionEquivLeft, optionEquivLeft_pderiv_none]
    have hEt : Algebra.FormallyEtale (MvPolynomial (Fin n) k)
        (Localization.Away (∏ j, d j)) := by
      have hprod : (∏ j, d j) = ∏ j, Polynomial.aeval (y j) (P₀ j).derivative :=
        Finset.prod_congr rfl (fun j _ => hder' j)
      rw [hprod]
      exact formallyEtale_away_product_implicit_derivatives y hy P₀ hP₀
    let : Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.Away (∏ j, d j)) := hEt
    have hs : φ (∏ j, d j) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgood j)
    obtain ⟨τ, hτ, hX⟩ := exists_selectedChart_expansion_of_etale_away (σ := Fin n) φ _ hs
    refine Or.inr ⟨hEt, hgood, τ, hτ, hX, ?_⟩
    let hpt := logHeightAff (fun j : η ⊕ Fin n =>
      j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k)))
    refine (hC φ y P (H+B) (add_nonneg hH hB) hPD' hPh).trans ?_
    have hp : 0 ≤ hpt := logHeightAff_nonneg _
    change C₀ * (1 + (H+B) + hpt) ≤ C₀ * (1+B) * (1+H+hpt)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC₀
    nlinarith [mul_nonneg hB hH, mul_nonneg hB hp]

#print axioms exists_selectedChart_cut_or_uniform_jets

end GonalityDensity
