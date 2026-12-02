import DensityMordellLangSelectedChartJetDichotomy
import DensityMordellLangSelectedChartWholeFibre

/-! # Selected-factor jets from the original homogeneous cutting equations -/

namespace GonalityDensity

open MvPolynomial Height

/-- The selected integral chart inherits bounded whole-fibre relations from a
containing affine cutting scheme with empty centre at infinity. They give either a bounded proper
derivative cut through the selected point or a genuine formally étale Taylor
expansion whose arithmetic input is linear in the cut and point heights. -/
theorem exists_selectedChart_cut_or_uniform_jets_of_affine_cuts
    {k σ ι : Type*} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {n : ℕ}
    (d₀ : ι → ℕ) (D : ℕ) (hD : ∀ i, d₀ i ≤ D) (S : ℕ) (hS : 1 ≤ S) :
    ∃ (B : ℕ) (C₀ C₁ C : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C ∧
    ∀ (F : ι → MvPolynomial (σ ⊕ Fin n) k),
      (∀ i, (F i).totalDegree ≤ d₀ i) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (homogeneousComponent (d₀ i) (F i))))).radical →
      (∀ i, (F i).support.card ≤ S) →
      let hF := Height.logHeightAff (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val)
      let H := C₀ + C₁ * hF
      ∀ {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
        [Algebra (MvPolynomial (Fin n) k) A] [IsScalarTower k (MvPolynomial (Fin n) k) A]
        [Module.Finite (MvPolynomial (Fin n) k) A] [FaithfulSMul (MvPolynomial (Fin n) k) A],
      ∀ (φ : A →ₐ[k] k) (y : σ → A), Algebra.adjoin (MvPolynomial (Fin n) k) (Set.range y) = ⊤ →
      (∀ i, MvPolynomial.aeval (Sum.elim y
        (fun j => algebraMap (MvPolynomial (Fin n) k) A (X j))) (F i) = 0) →
      ∃ P : σ → MvPolynomial (Option (Fin n)) k,
        (∀ j, (P j).totalDegree ≤ B) ∧
        (∀ j m, Height.logHeight₁ ((P j).coeff m) ≤ H +
          Module.finrank ℚ k * (2 * ((n+1) * B) : ℕ) * Real.log 2) ∧
        (∀ j, MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (y j)
          (etaleCoordinate (k := k))) (P j) = 0) ∧
        let d (j : σ) := MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (y j)
          (etaleCoordinate (k := k))) (pderiv none (P j))
        (∀ j, d j ≠ 0) ∧
        ((∃ j, (pderiv none (P j)).totalDegree ≤ B ∧
          (pderiv none (P j)).logHeight ≤ (2 ^ (Fintype.card (Option (Fin n)) * B) : ℕ) *
            (H + Module.finrank ℚ k * (2 * ((n+1) * B) : ℕ) * Real.log 2 +
              totalWeight k * Real.log (B+1)) ∧ Ideal.span {d j} ≠ ⊥ ∧
          Ideal.span {d j} ≤ RingHom.ker φ.toRingHom) ∨
        (Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.Away (∏ j, d j)) ∧
        (∀ j, φ (d j) ≠ 0) ∧
        ∃ τ : A →ₐ[k] MvPowerSeries (Fin n) k,
          (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
          (∀ i : Fin n, τ (etaleCoordinate (k := k) i) =
            MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i) ∧
          logHeightAff (etaleJetHeightInput φ y P) ≤ C * (1 + hF +
            logHeightAff (fun j : σ ⊕ Fin n => j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k)))))) := by
  let R := MvPolynomial (Fin n) k
  let K := FractionRing R
  obtain ⟨B,C₀,C₁,hC₀,hC₁,hW⟩ :=
    exists_uniform_affine_coordinate_eliminants (k := k) (σ := σ) (r := n) d₀ D hD S hS
  obtain ⟨c,hc,hJet⟩ := exists_selectedChart_cut_or_uniform_jets (k := k) (η := σ) n B
  refine ⟨B,C₀,C₁,c*(1+C₀+C₁),hC₀,hC₁,by positivity,?_⟩
  intro F hHom hCenter hSF hF H A _ _ _ _ _ _ _ φ y hy hFvan
  let L := FractionRing A
  let : Algebra K L := FractionRing.liftAlgebra R L
  let : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  let e : A →ₐ[R] L := IsScalarTower.toAlgHom R A L
  have he : Function.Injective e := IsFractionRing.injective A L
  obtain ⟨W, hW⟩ := hW F hHom hCenter hSF
  have hInt (j : σ) : IsIntegral K (e (y j)) :=
    ((Algebra.IsIntegral.isIntegral (R := R) (y j)).map e).tower_top (A := K)
  have hVan (j : σ) : Polynomial.aeval (e (y j)) (normVariableMap (K := K) (W j)) = 0 :=
    selectedChart_coordinate_annihilator_of_wholeFibre e y F hFvan j (W j) (hW j).2.2.2
  have hf₀ : 0 ≤ hF := logHeightAff_nonneg _
  have hH₀ : 0 ≤ H := add_nonneg hC₀ (mul_nonneg hC₁ hf₀)
  obtain ⟨P,hPdeg,hPcoeff,hPvan,hPder,hAlt⟩ := hJet e he φ y hy W H hH₀
    (fun j => (hW j).1) (fun j => (hW j).2.1) (fun j => (hW j).2.2.1) hInt hVan
  refine ⟨P,hPdeg,hPcoeff,hPvan,hPder,?_⟩
  rcases hAlt with hbad | ⟨hEt,hgood,τ,hτ,hX,hheight⟩
  · exact Or.inl hbad
  · refine Or.inr ⟨hEt,hgood,τ,hτ,hX,hheight.trans ?_⟩
    let hpt := logHeightAff (fun j : σ ⊕ Fin n =>
      j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k)))
    have hhpt : 0 ≤ hpt := logHeightAff_nonneg _
    change c*(1+H+hpt) ≤ c*(1+C₀+C₁)*(1+hF+hpt)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    dsimp only [H]
    nlinarith [mul_nonneg hC₀ hf₀, mul_nonneg hC₀ hhpt, mul_nonneg hC₁ hhpt]

/-- The selected-chart jet alternative for homogeneous inputs. -/
theorem exists_selectedChart_cut_or_uniform_jets_of_homogeneous_cuts
    {k σ ι : Type*} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {n : ℕ}
    (d₀ : ι → ℕ) (D : ℕ) (hD : ∀ i, d₀ i ≤ D) (S : ℕ) (hS : 1 ≤ S) :
    ∃ (B : ℕ) (C₀ C₁ C : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C ∧
    ∀ (F : ι → MvPolynomial (σ ⊕ Fin n) k),
      (∀ i, (F i).IsHomogeneous (d₀ i)) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))).radical →
      (∀ i, (F i).support.card ≤ S) →
      let hF := Height.logHeightAff (fun u : Σ i : ι, (F i).support ↦ (F u.1).coeff u.2.val)
      let H := C₀ + C₁ * hF
      ∀ {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
        [Algebra (MvPolynomial (Fin n) k) A] [IsScalarTower k (MvPolynomial (Fin n) k) A]
        [Module.Finite (MvPolynomial (Fin n) k) A] [FaithfulSMul (MvPolynomial (Fin n) k) A],
      ∀ (φ : A →ₐ[k] k) (y : σ → A), Algebra.adjoin (MvPolynomial (Fin n) k) (Set.range y) = ⊤ →
      (∀ i, MvPolynomial.aeval (Sum.elim y
        (fun j => algebraMap (MvPolynomial (Fin n) k) A (X j))) (F i) = 0) →
      ∃ P : σ → MvPolynomial (Option (Fin n)) k,
        (∀ j, (P j).totalDegree ≤ B) ∧
        (∀ j m, Height.logHeight₁ ((P j).coeff m) ≤ H +
          Module.finrank ℚ k * (2 * ((n+1) * B) : ℕ) * Real.log 2) ∧
        (∀ j, MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (y j)
          (etaleCoordinate (k := k))) (P j) = 0) ∧
        let d (j : σ) := MvPolynomial.aeval (fun v : Option (Fin n) => v.elim (y j)
          (etaleCoordinate (k := k))) (pderiv none (P j))
        (∀ j, d j ≠ 0) ∧
        ((∃ j, (pderiv none (P j)).totalDegree ≤ B ∧
          (pderiv none (P j)).logHeight ≤ (2 ^ (Fintype.card (Option (Fin n)) * B) : ℕ) *
            (H + Module.finrank ℚ k * (2 * ((n+1) * B) : ℕ) * Real.log 2 +
              totalWeight k * Real.log (B+1)) ∧ Ideal.span {d j} ≠ ⊥ ∧
          Ideal.span {d j} ≤ RingHom.ker φ.toRingHom) ∨
        (Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.Away (∏ j, d j)) ∧
        (∀ j, φ (d j) ≠ 0) ∧
        ∃ τ : A →ₐ[k] MvPowerSeries (Fin n) k,
          (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
          (∀ i : Fin n, τ (etaleCoordinate (k := k) i) =
            MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i) ∧
          logHeightAff (etaleJetHeightInput φ y P) ≤ C * (1 + hF +
            logHeightAff (fun j : σ ⊕ Fin n => j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k)))))) := by
  obtain ⟨B,C₀,C₁,C,h₀,h₁,hC,h⟩ :=
    exists_selectedChart_cut_or_uniform_jets_of_affine_cuts (k := k) (σ := σ) (n := n) d₀ D hD S hS
  refine ⟨B,C₀,C₁,C,h₀,h₁,hC,?_⟩
  intro F hF hCenter hSF
  have he (i : ι) : homogeneousComponent (d₀ i) (F i) = F i :=
    homogeneousComponent_eq_self (hF i)
  exact @h F (fun i => (hF i).totalDegree_le) (by simpa only [he] using hCenter) hSF

#print axioms exists_selectedChart_cut_or_uniform_jets_of_affine_cuts
#print axioms exists_selectedChart_cut_or_uniform_jets_of_homogeneous_cuts

end GonalityDensity
