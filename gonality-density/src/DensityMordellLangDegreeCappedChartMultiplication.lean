import DensityMordellLangOriginalChartMultiplication

namespace GonalityDensity

open MvPolynomial Finset Matrix Height AdmissibleAbsValues HomogeneousLocalization
universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Uniform local exact lifts for any degrees of the containing equations
within the prescribed common cap. -/
theorem exists_degreeCapped_originalProjectiveChart_multiplication_lifts
    {k σ ι α : Type u} [Field k] [NumberField k] [Fintype σ] [Fintype ι]
    [DecidableEq σ] [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α] {n : ℕ} (B₀ D : ℕ) :
    ∃ (Bmax Emax Smax : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (I : HomogeneousIdeal (homogeneousSubmodule α k))
      [IsDomain (MvPolynomial α k ⧸ I.toIdeal)]
      (M : Fin (n+1) → α → k) (i : Fin (n+1))
      (b : Module.Basis (Option (σ ⊕ Fin n)) k (α → k)),
      (∀ a b', ∃ t : ℕ, t ≤ B₀ ∧ b a b' = (t : k)) →
      b none = M i →
      (∀ j : Fin n, b (some (Sum.inr j)) = M (i.succAbove j)) →
      ∀ (F : ι → MvPolynomial α k), (∀ a, ∃ d ≤ D, (F a).IsHomogeneous d) →
      (∀ a, F a ∈ I.toIdeal) →
      Ideal.span (Set.range (X : α → MvPolynomial α k)) ≤
        (Ideal.span (Set.range F ∪ Set.range (projectionLinearForm M))).radical →
      let H := I.quotientGrading
      let g := gradedPolynomialProjection I M
      let p := gradedPolynomialFrame I b
      Function.Injective g →
      let P := MvPolynomial (Fin n) k
      let A := projectionSourceChart g i 1
      let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
      letI : Algebra P A := ρ.toAlgebra
      letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
      letI : SMul k A := (ρ.comp MvPolynomial.C).toAlgebra.toSMul
      let y := projectionChartComplementaryCoordinates H g p i
      let x : Option (σ ⊕ Fin n) → A := fun v ↦ projectionChartReadCone g i 1 (p (X v))
      ∃ (N E : ℕ), Fintype.card (criticalLowMonomials σ N) ≤ Bmax ∧
      let B := criticalLowMonomials σ N
      let u (j : B) : A := MvPolynomial.aeval y (monomial j.val 1)
      let V := Option (σ × B × B) × weightedAuxiliaryBox (fun _ : Fin n ↦ E)
      ∃ (j₀ : B) (δ : P) (M : Option (σ ⊕ Fin n) → Matrix B B P) (v : V → k),
        u j₀ = 1 ∧ δ ≠ 0 ∧
        (∀ l b, ρ δ * (x l * u b) = ∑ a, ρ (M l a b) * u a) ∧
        (∀ l a b t, (M l a b).degreeOf t ≤ Emax) ∧
        (∀ l a b, (M l a b).support.card ≤ Smax) ∧
        (∀ l a b t, (M l a b).coeff t = 0 ∨ ∃ e, (M l a b).coeff t = v e) ∧
        logHeightAff v ≤ C * (1+∑ a, (F a).logHeight) := by
  classical
  choose N E S C hC h using fun d : ι → Fin (D+1) ↦
    exists_originalProjectiveChart_multiplication_lifts (k := k) (σ := σ) (α := α)
      (n := n) B₀ (fun a ↦ (d a).val) D (fun a ↦ Nat.le_of_lt_succ (d a).isLt)
  let br (d : ι → Fin (D+1)) := Fintype.card (criticalLowMonomials σ (N d))
  let er (d : ι → Fin (D+1)) := E d + 1
  let Cmax := ∑ d, C d
  refine ⟨univ.sup br,univ.sup er,univ.sup S,Cmax,sum_nonneg (fun d _ ↦ hC d),?_⟩
  intro I _ M i b hb hzero hsucc F hF hFvan hCenter H g p hi P A ρ y x
  choose da ha hd using hF
  let a (j : ι) : Fin (D+1) := ⟨da j,Nat.lt_succ_iff.mpr (ha j)⟩
  obtain ⟨j₀,δ,T,v,hu,hδ,hT,hTD,hTS,hTV,hV⟩ :=
    h a I M i b hb hzero hsucc F hd hFvan hCenter hi
  refine ⟨N a,E a,Finset.le_sup (f := br) (mem_univ a),j₀,δ,T,v,hu,hδ,hT,?_,?_,hTV,?_⟩
  · intro l b b' t
    exact (hTD l b b' t).trans (Finset.le_sup (f := er) (mem_univ a))
  · intro l b b'
    exact (hTS l b b').trans (Finset.le_sup (f := S) (mem_univ a))
  · have hh : 0 ≤ ∑ j, (F j).logHeight := sum_nonneg (fun _ _ ↦ MvPolynomial.logHeight_nonneg _)
    exact hV.trans (mul_le_mul_of_nonneg_right
      (single_le_sum (f := C) (fun d _ ↦ hC d) (mem_univ a)) (by positivity))

end GonalityDensity

#print axioms GonalityDensity.exists_degreeCapped_originalProjectiveChart_multiplication_lifts
