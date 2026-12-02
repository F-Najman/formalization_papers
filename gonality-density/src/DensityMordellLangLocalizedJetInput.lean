import DensityMordellLangVojtaReciprocalJets
import DensityMordellLangSelectedChartJetDichotomy

/-! # Transport of point heights and Taylor expansions to an étale principal chart -/

namespace GonalityDensity

open MvPolynomial Finset Height

variable {F k A σ η : Type*} [Field F] [Field k] [Algebra k F]
  [CommRing A] [Algebra k A] [Algebra (MvPolynomial σ k) A]
  [IsScalarTower k (MvPolynomial σ k) A]

/-- On the chosen principal chart the residue evaluation, actual Taylor
series, implicit relations and their entire arithmetic height input agree
with the ones on the coordinate ring before localization. -/
theorem exists_localized_chart_jet_data
    (φ : A →ₐ[k] F) (τ : A →ₐ[k] MvPowerSeries σ F)
    (hτ : ∀ a, MvPowerSeries.constantCoeff (τ a) = φ a)
    (hX : ∀ i : σ, τ (etaleCoordinate (k := k) i) =
      MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i)
    (v : A) (hv : φ v ≠ 0) (y : η → A) (P : η → MvPolynomial (Option σ) k) :
    let B := Localization.Away v
    let j := IsScalarTower.toAlgHom k A B
    ∃ (φ' : B →ₐ[k] F) (τ' : B →ₐ[k] MvPowerSeries σ F),
      (∀ a, φ' (j a) = φ a) ∧ (∀ a, τ' (j a) = τ a) ∧
      (∀ b, MvPowerSeries.constantCoeff (τ' b) = φ' b) ∧
      (∀ i : σ, τ' (etaleCoordinate (k := k) i) =
        MvPowerSeries.C (φ' (etaleCoordinate (k := k) i)) + MvPowerSeries.X i) ∧
      (∀ a : η, ∀ T : MvPolynomial (Option σ) k,
        aeval (fun q ↦ q.elim (j (y a)) (etaleCoordinate (k := k))) T =
          j (aeval (fun q ↦ q.elim (y a) (etaleCoordinate (k := k))) T)) ∧
      etaleJetHeightInput φ' (j ∘ y) P = etaleJetHeightInput φ y P := by
  intro B j
  let hu : IsUnit (τ v) := MvPowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (hτ v ▸ hv))
  let φ' : B →ₐ[k] F := IsLocalization.Away.liftAlgHom v (isUnit_iff_ne_zero.mpr hv)
  let τ' : B →ₐ[k] MvPowerSeries σ F := IsLocalization.Away.liftAlgHom v hu
  have he (a : A) : φ' (j a) = φ a := IsLocalization.Away.lift_eq v (isUnit_iff_ne_zero.mpr hv) a
  have ht (a : A) : τ' (j a) = τ a := IsLocalization.Away.lift_eq v hu a
  have hC : (MvPowerSeries.constantCoeff.comp τ'.toRingHom) = φ'.toRingHom := by
    apply IsLocalization.ringHom_ext (.powers v)
    ext1 a
    exact (congrArg MvPowerSeries.constantCoeff (ht a)).trans ((hτ a).trans (he a).symm)
  have hj (i : σ) : j (etaleCoordinate (A := A) (k := k) i) = etaleCoordinate (A := B) (k := k) i :=
    (IsScalarTower.algebraMap_apply (MvPolynomial σ k) A B (X i)).symm
  have hev (a : η) (T : MvPolynomial (Option σ) k) :
      aeval (fun q ↦ q.elim (j (y a)) (etaleCoordinate (A := B) (k := k))) T =
        j (aeval (fun q ↦ q.elim (y a) (etaleCoordinate (A := A) (k := k))) T) := by
    have hh : j.comp (aeval (fun q : Option σ ↦ q.elim (y a) (etaleCoordinate (k := k)))) =
        aeval (fun q : Option σ ↦ q.elim (j (y a)) (etaleCoordinate (k := k))) := by
      apply MvPolynomial.algHom_ext
      intro q
      cases q with
      | none => simp
      | some i => simpa using hj i
    exact (DFunLike.congr_fun hh T).symm
  refine ⟨φ',τ',he,ht,fun b ↦ DFunLike.congr_fun hC b,?_,hev,?_⟩
  · intro i
    rw [← hj,ht,he,hX]
  · funext i
    rcases i with (a|b) | (a|b)
    · exact he (y a)
    · dsimp [etaleJetHeightInput]
      rw [← hj,he]
    · rfl
    · change (φ' (aeval (fun q ↦ q.elim (j (y b)) (etaleCoordinate (k := k)))
        (pderiv none (P b))))⁻¹ = _
      rw [hev,he]
      rfl

end GonalityDensity

#print axioms GonalityDensity.exists_localized_chart_jet_data
