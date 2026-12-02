import DensityMordellLangActualProjectiveJetDichotomy
import DensityMordellLangActualProjectionChartInput
import DensityMordellLangActualChartHomogeneousCut
import DensityMordellLangAffineChartCutNormalization
import DensityMordellLangSelectedChartJetsFromCuts

/-! # Uniform jets or a derivative equation on the actual projective chart -/

open AlgebraicGeometry CategoryTheory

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
theorem exists_actualProjectiveChart_homogeneous_cut_or_uniform_jets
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
        ((∃ (T : MvPolynomial (Option (σ ⊕ Fin n)) k)
            (b : ℕ) (Z : Scheme.{u}) (j : Z ⟶ Proj H),
            b ≤ B + 1 ∧ T.IsHomogeneous b ∧ T.totalDegree ≤ B + 1 ∧
            T.logHeight ≤ C * (1+hCut) ∧ IsClosedImmersion j ∧
            Set.range j = (Proj.basicOpen H (p T) : Set (Proj H))ᶜ ∧
            Set.range j ≠ Set.univ ∧
            Proj.awayι H _ (g.map_mem ((isHomogeneous_X k i).C_mul (1:k)⁻¹))
              Nat.one_pos
              (PrimeSpectrum.comap φ.toRingHom (IsLocalRing.closedPoint k)) ∈ Set.range j) ∨
          (Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.Away (∏ j, δ j)) ∧
            (∀ j, φ (δ j) ≠ 0) ∧
            ∃ τ : A →ₐ[k] MvPowerSeries (Fin n) k,
              (∀ a, MvPowerSeries.constantCoeff (τ a) = φ a) ∧
              (∀ j : Fin n, τ (etaleCoordinate (k := k) j) =
                MvPowerSeries.C (φ (etaleCoordinate (k := k) j)) + MvPowerSeries.X j) ∧
              logHeightAff (etaleJetHeightInput φ y P) ≤ C * (1+hCut+hPoint))) := by
  classical
  obtain ⟨B,C,hC,h⟩ :=
    exists_actualProjectiveChart_cut_or_uniform_jets (k := k) (σ := σ) (n := n) d₀ D hd₀
  refine ⟨B,C,hC,?_⟩
  intro R _ _ _ H _ g p hg hi hp i hpC hzero hsucc eval hconst hu F hF hFvan hCenter
    hCut hPoint A ρ y φ
  letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
  letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  obtain ⟨P,hPd,hPv,hPder,hj⟩ :=
    h H g p hg hi hp i hpC hzero hsucc eval hconst hu F hF hFvan hCenter
  refine ⟨P,hPd,hPv,hPder,?_⟩
  rcases hj with ⟨j,hjDeg,hjHeight,hjvan⟩ | hj
  · let e : Option (Fin n) → σ ⊕ Fin n := fun v => v.elim (Sum.inl j) Sum.inr
    have he : Function.Injective e := by
      intro a b h
      cases a <;> cases b <;> simpa [e] using h
    let G := MvPolynomial.rename e (pderiv none (P j))
    have hGd : G.totalDegree ≤ B := (totalDegree_rename_le _ _).trans hjDeg
    have hGh : G.logHeight ≤ C * (1+hCut) :=
      (logHeight_rename _ he).trans_le hjHeight
    have hGv : aeval (Sum.elim y (etaleCoordinate (k := k))) G =
        aeval (fun v : Option (Fin n) => v.elim (y j) (etaleCoordinate (k := k)))
          (pderiv none (P j)) := by
      dsimp only [G]
      rw [aeval_rename]
      congr
      funext v
      cases v <;> rfl
    obtain ⟨T,Z,j',hT,hTd,hTh,hji,hr,hproper,hpt⟩ :=
      exists_homogeneous_cut_of_actual_chart_equation H g p i hp hpC hzero hsucc eval hconst hu G
        (hGv ▸ hPder j) (by rw [hGv]; exact hjvan)
    exact Or.inl ⟨T,G.totalDegree+1,Z,j',Nat.succ_le_succ hGd,hT,
      hTd.trans (Nat.succ_le_succ hGd),hTh.trans_le hGh,hji,hr,hproper,hpt⟩
  · exact Or.inr hj

#print axioms exists_actualProjectiveChart_homogeneous_cut_or_uniform_jets

end GonalityDensity
