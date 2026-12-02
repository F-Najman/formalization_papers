import DensityMordellLangUniversalProjectionPresentation
import DensityMordellLangUniversalProjectionRelationHeight

/-! # Exact relation equations with uniform degrees and heights -/

namespace GonalityDensity

open MvPolynomial Finset Height
open scoped Nat

variable {k σ ι : Type*} [Field k] [NumberField k] [Fintype σ] [Fintype ι]
  [DecidableEq σ] [DecidableEq ι] {r : ℕ}

private structure HomogeneousTopProfile (σ : Type*) (d : ι → ℕ) (N : ℕ) where
  columns : Finset (ι × (σ →₀ ℕ))
  exponents : columns ≃ {a : σ →₀ ℕ // a.degree = N+1}
  degree : ∀ t ∈ columns, t.2.degree + d t.1 = N+1

private noncomputable def HomogeneousTopProfile.encode [Finite σ] {d : ι → ℕ} {N : ℕ}
    (p : HomogeneousTopProfile σ d N) (a : {a : σ →₀ ℕ // a.degree = N+1}) :
    ι × criticalLowMonomials σ (N+1) :=
  let t := p.exponents.symm a
  (t.val.1, ⟨t.val.2,(mem_criticalLowMonomials _ _).mpr (by
    have hh := p.degree _ t.property
    omega)⟩)

private theorem HomogeneousTopProfile.finite (d : ι → ℕ) (N : ℕ) :
    Finite (HomogeneousTopProfile σ d N) := by
  classical
  apply Finite.of_injective (fun p : HomogeneousTopProfile σ d N ↦ p.encode)
  intro p q hpq
  have hVal (a : {a : σ →₀ ℕ // a.degree = N+1}) :
      (p.exponents.symm a).val = (q.exponents.symm a).val :=
    congrArg (fun z : ι × criticalLowMonomials σ (N+1) ↦ (z.1,z.2.val)) (congrFun hpq a)
  have hc : p.columns = q.columns := by
    ext x
    constructor
    · intro hx
      have hh := (q.exponents.symm (p.exponents ⟨x,hx⟩)).property
      have he := hVal (p.exponents ⟨x,hx⟩)
      simp only [Equiv.symm_apply_apply] at he
      rwa [← he] at hh
    · intro hx
      have hh := (p.exponents.symm (q.exponents ⟨x,hx⟩)).property
      have he := hVal (q.exponents ⟨x,hx⟩)
      simp only [Equiv.symm_apply_apply] at he
      simpa only [he] using hh
  cases p with
  | mk ps pe ph =>
    cases q with
    | mk qs qe qh =>
      change ps = qs at hc
      subst qs
      have he : pe = qe := by
        apply Equiv.symm_bijective.injective
        apply Equiv.ext
        intro a
        exact Subtype.ext (hVal a)
      subst qe
      rfl

set_option maxHeartbeats 850000 in
/-- Uniform arithmetic bounds for exact low-monomial relation tests in all
homogeneous projections with empty centre and the prescribed cut degrees.
The constants are independent of the actual cut coefficients and the
specialized generic fibre. -/
theorem exists_uniform_homogeneousProjectionRelationBounds_at_cutoff (d : ι → ℕ) (N : ℕ)
    (hN : ∀ g : ι → MvPolynomial σ k, (∀ i, (g i).IsHomogeneous (d i)) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤ (Ideal.span (Set.range g)).radical →
      ∀ p : MvPolynomial σ k, p.IsHomogeneous (N+1) → p ∈ Ideal.span (Set.range g)) :
    ∃ (M D : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k) (_ : ∀ i, (F i).IsHomogeneous (d i)),
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))).radical →
      ∀ {K : Type*} [Field K] [Algebra (MvPolynomial (Fin r) k) K],
      let B := criticalLowMonomials σ N
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      let x : CenterCoeffIndex (σ ⊕ Fin r) d → k := fun q ↦ (F q.1).coeff q.2.val
      ∃ (m : ℕ) (Z : Fin m → B → MvPolynomial (Fin r) k),
        m ≤ M ∧ (∀ t j a, (Z t j).degreeOf a ≤ D) ∧
        (∀ y : B → K, (∑ j : B, y j • Ideal.Quotient.mk I (monomial j.val 1)) = 0 ↔
          y ∈ Submodule.span K (Set.range (fun t : Fin m ↦ fun j ↦
            algebraMap (MvPolynomial (Fin r) k) K (Z t j)))) ∧
        ∀ {U : Type*} [Finite U] (t : U → Fin m) (j : U → B) (a : U → Fin r →₀ ℕ),
          Height.logHeightAff (fun u ↦ (Z (t u) (j u)).coeff (a u)) ≤
            C₀ + C₁ * Height.logHeightAff x := by
  classical
  let B := criticalLowMonomials σ N
  let Q := HomogeneousTopProfile σ d N
  let : Finite Q := HomogeneousTopProfile.finite d N
  let : Fintype Q := Fintype.ofFinite _
  choose m Z hZ using fun p : Q ↦ exists_universal_homogeneousProjectionRelationColumns
    (k := k) (r := r) d N p.columns p.degree p.exponents
  choose C₀ C₁ hC₀ hC₁ hArith using fun p : Q ↦
    exists_uniform_height_of_polynomialSpecialization
      (fun i : Fin (m p) × B ↦ Z p i.1 i.2)
  let dLocal (p : Q) : ℕ := ∑ i : Fin (m p) × B, (Z p i.1 i.2).totalDegree
  refine ⟨∑ p : Q,m p,∑ p : Q,dLocal p,∑ p : Q,C₀ p,∑ p : Q,C₁ p,
    sum_nonneg (fun p _ ↦ hC₀ p),sum_nonneg (fun p _ ↦ hC₁ p),?_⟩
  intro F hF hCenter K _ _ B' I x
  have hTop := hN (fun i ↦ homogeneousProjectionCenterCut (F i))
    (fun i ↦ homogeneousProjectionCenterCut_isHomogeneous (hF i)) hCenter
  obtain ⟨s,e,hs,hΔ⟩ := exists_nonvanishing_universal_homogeneousProjectionMinor
    F d N hF hTop (K := K)
  let p : Q := ⟨s,e,hs⟩
  let P := homogeneousProjectionCoefficientSpecialization d F
  let Z₀ (t : Fin (m p)) (j : B) := P (Z p t j)
  refine ⟨m p,Z₀,?_,?_,?_,?_⟩
  · exact single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (mem_univ p)
  · intro t j a
    have hh := (hArith p x).1 (t,j) a
    refine hh.trans ((degreeOf_le_totalDegree _ _).trans ?_)
    exact (single_le_sum (f := fun i : Fin (m p) × B ↦ (Z p i.1 i.2).totalDegree)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ (t,j))).trans
      (single_le_sum (f := dLocal) (fun _ _ ↦ Nat.zero_le _) (mem_univ p))
  · exact hZ p F hF hΔ
  · intro U _ t j a
    have hh := (hArith p x).2 (fun u ↦ (t u,j u)) a
    refine hh.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (Height.logHeightAff_nonneg x)))
    · exact single_le_sum (f := C₀) (fun q _ ↦ hC₀ q) (mem_univ p)
    · exact single_le_sum (f := C₁) (fun q _ ↦ hC₁ q) (mem_univ p)
theorem exists_uniform_homogeneousProjectionRelationBounds (d : ι → ℕ) :
    ∃ (N M D : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k) (_ : ∀ i, (F i).IsHomogeneous (d i)),
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i)))).radical →
      ∀ {K : Type*} [Field K] [Algebra (MvPolynomial (Fin r) k) K],
      let B := criticalLowMonomials σ N
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      let x : CenterCoeffIndex (σ ⊕ Fin r) d → k := fun q ↦ (F q.1).coeff q.2.val
      ∃ (m : ℕ) (Z : Fin m → B → MvPolynomial (Fin r) k),
        m ≤ M ∧ (∀ t j a, (Z t j).degreeOf a ≤ D) ∧
        (∀ y : B → K, (∑ j : B, y j • Ideal.Quotient.mk I (monomial j.val 1)) = 0 ↔
          y ∈ Submodule.span K (Set.range (fun t : Fin m ↦ fun j ↦
            algebraMap (MvPolynomial (Fin r) k) K (Z t j)))) ∧
        ∀ {U : Type*} [Finite U] (t : U → Fin m) (j : U → B) (a : U → Fin r →₀ ℕ),
          Height.logHeightAff (fun u ↦ (Z (t u) (j u)).coeff (a u)) ≤
            C₀ + C₁ * Height.logHeightAff x := by
  obtain ⟨N,hN⟩ := exists_uniform_homogeneousCenterLayer (k := k) (σ := σ) d
  exact ⟨N,exists_uniform_homogeneousProjectionRelationBounds_at_cutoff (k := k) (σ := σ) (r := r) d N hN⟩

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_homogeneousProjectionRelationBounds
