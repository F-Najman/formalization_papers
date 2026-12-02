import DensityMordellLangEtaleJetArithmetic

/-! # The parameter coordinates in the actual chart jet family -/

open MvPolynomial Finset Height AdmissibleAbsValues

namespace GonalityDensity

variable {k A η σ : Type*} [Field k] [NumberField k] [CommRing A] [Algebra k A]
  [Fintype η] [Fintype σ] [Algebra (MvPolynomial σ k) A]

/-- The full chart includes both the implicit coordinates and the projection parameters. -/
noncomputable abbrev fullEtaleChartCoordinate (y : η → A) : η ⊕ σ → A :=
  Sum.elim y (etaleCoordinate (k := k))

/-- The projection parameter itself satisfies a linear implicit equation with unit derivative. -/
noncomputable def fullEtaleChartEquation (P : η → MvPolynomial (Option σ) k) :
    η ⊕ σ → MvPolynomial (Option σ) k :=
  Sum.elim P (fun j => X none - X (some j))

theorem fullEtaleChartEquation_vanishes
    (y : η → A) (P : η → MvPolynomial (Option σ) k)
    (hP : ∀ j, aeval (fun q => q.elim (y j) (etaleCoordinate (k := k))) (P j) = 0) :
    ∀ j, aeval (fun q => q.elim (fullEtaleChartCoordinate (k := k) (σ := σ) y j) (etaleCoordinate (k := k)))
      (fullEtaleChartEquation P j) = 0 := by
  intro j
  cases j with
  | inl j => exact hP j
  | inr j => simp [fullEtaleChartEquation]

theorem fullEtaleChartEquation_derivative_nonzero
    (φ : A →ₐ[k] k) (y : η → A) (P : η → MvPolynomial (Option σ) k)
    (hR : ∀ j, φ (aeval (fun q => q.elim (y j) (etaleCoordinate (k := k)))
      (pderiv none (P j))) ≠ 0) :
    ∀ j, φ (aeval (fun q => q.elim (fullEtaleChartCoordinate (k := k) (σ := σ) y j) (etaleCoordinate (k := k)))
      (pderiv none (fullEtaleChartEquation P j))) ≠ 0 := by
  classical
  intro j
  cases j with
  | inl j => exact hR j
  | inr j => simp [fullEtaleChartEquation,pderiv_X]

theorem fullEtaleChartEquation_degree_support
    (P : η → MvPolynomial (Option σ) k) (D S : ℕ)
    (hD : ∀ j, (P j).totalDegree ≤ D) (hS : ∀ j, (P j).support.card ≤ S) :
    ∀ j, (fullEtaleChartEquation P j).totalDegree ≤ max D 1 ∧
      (fullEtaleChartEquation P j).support.card ≤ max S 2 := by
  classical
  intro j
  cases j with
  | inl j => exact ⟨(hD j).trans (le_max_left ..),(hS j).trans (le_max_left ..)⟩
  | inr j =>
    constructor
    · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    · apply (Finset.card_le_card (MvPolynomial.support_sub _ _ _)).trans
      apply (Finset.card_union_le _ _).trans
      simp only [support_X,Finset.card_singleton]
      exact le_max_right ..

theorem logHeightAff_fullEtaleChartInput_le
    (φ : A →ₐ[k] k) (y : η → A) (P : η → MvPolynomial (Option σ) k) :
    logHeightAff (etaleJetHeightInput φ (fullEtaleChartCoordinate (k := k) (σ := σ) y) (fullEtaleChartEquation P)) ≤
      logHeightAff (etaleJetHeightInput φ y P) := by
  classical
  let x := etaleJetHeightInput φ y P
  let z := etaleJetHeightInput φ (fullEtaleChartCoordinate (k := k) (σ := σ) y) (fullEtaleChartEquation P)
  have h (v : AbsoluteValue k ℝ) (i : _) : v (z i) ≤ max (⨆ i, v (x i)) 1 := by
    have old (j : _) : v (x j) ≤ max (⨆ i, v (x i)) 1 :=
      (le_ciSup (Finite.bddAbove_range (fun j => v (x j))) j).trans (le_max_left _ _)
    have one : (1 : ℝ) ≤ max (⨆ i, v (x i)) 1 := le_max_right _ _
    rcases i with ((j | j) | j) | (⟨j,a⟩ | j)
    · exact old (.inl (.inl j))
    · exact old (.inl (.inr j))
    · exact old (.inl (.inr j))
    · cases j with
      | inl j => exact old (.inr (.inl ⟨j,a⟩))
      | inr j =>
        change v (algebraMap k k (((X none : MvPolynomial (Option σ) k) - X (some j)).coeff a.val)) ≤ _
        simp only [Algebra.algebraMap_self,RingHom.id_apply,AddMonoidAlgebra.coeff_sub_apply,coeff_X]
        split_ifs <;> simp [one]
    · cases j with
      | inl j => exact old (.inr (.inr j))
      | inr j =>
        change v (φ (aeval _ (pderiv none (X none - X (some j)))))⁻¹ ≤ _
        simpa [pderiv_X] using one
  have hh := logHeightAff_le_of_local_affineFactor_pow x z 1 le_rfl 1
    (fun v _ i => by simpa using h v i) (fun v i => by simpa using h v.val i)
  simpa [x,z] using hh

#print axioms fullEtaleChartEquation_vanishes
#print axioms fullEtaleChartEquation_derivative_nonzero
#print axioms fullEtaleChartEquation_degree_support
#print axioms logHeightAff_fullEtaleChartInput_le

end GonalityDensity
