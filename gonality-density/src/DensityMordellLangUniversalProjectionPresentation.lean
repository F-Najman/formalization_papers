import DensityMordellLangUniversalCenterLayer
import DensityMordellLangLocalizedBorderRelations

/-! # Polynomial presentations shared by varying homogeneous projections -/

namespace GonalityDensity

open MvPolynomial Finset Submodule

variable {k σ ι : Type*} [Field k] [Fintype σ] [Fintype ι] {r : ℕ}

private theorem sumAlgEquiv_map_natural {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]
    (g : R →+* S) (F : MvPolynomial (σ ⊕ τ) R) :
    map (map g) (sumAlgEquiv R σ τ F) = sumAlgEquiv S σ τ (map g F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem sumAlgEquiv_totalDegree_le {R σ τ : Type*} [CommSemiring R]
    (F : MvPolynomial (σ ⊕ τ) R) :
    (sumAlgEquiv R σ τ F).totalDegree ≤ F.totalDegree := by
  apply Finset.sup_le
  intro a ha
  obtain ⟨u,hu⟩ := MvPolynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp ha)
  have he : ((sumAlgEquiv R σ τ F).coeff a).coeff u = F.coeff (a.sumElim u) := by
    change ((AddMonoidAlgebra.domCongr R R Finsupp.sumFinsuppAddEquivProdFinsupp F).coeff (a,u)) = _
    rw [AddMonoidAlgebra.coeff_domCongr]
    rfl
  have hh : a.sumElim u ∈ F.support := by
    rw [MvPolynomial.mem_support_iff, ← he]
    exact MvPolynomial.mem_support_iff.mp hu
  have hd := le_totalDegree hh
  have hdeg : (a.sumElim u).degree = a.degree + u.degree := by
    simp only [Finsupp.degree_eq_weight_one, Finsupp.sumElim_eq_add, map_add, Finsupp.weight_mapDomain]
    rfl
  change (a.sumElim u).degree ≤ F.totalDegree at hd
  rw [hdeg] at hd
  change a.degree ≤ F.totalDegree
  omega

/-- The generic cut with all homogeneous cut coefficients and projection
parameters left as polynomial variables. -/
noncomputable def universalHomogeneousProjectionCut (d : ι → ℕ) (i : ι) :
    MvPolynomial σ (MvPolynomial (Fin r) (MvPolynomial (CenterCoeffIndex (σ ⊕ Fin r) d) k)) :=
  sumAlgEquiv _ σ (Fin r) (universalCenterCut d i)

/-- Substitution of the actual cut coefficients leaves the projection
parameters as indeterminates. -/
noncomputable def homogeneousProjectionCoefficientSpecialization (d : ι → ℕ)
    (F : ι → MvPolynomial (σ ⊕ Fin r) k) :
    MvPolynomial (Fin r) (MvPolynomial (CenterCoeffIndex (σ ⊕ Fin r) d) k) →+*
      MvPolynomial (Fin r) k :=
  map (eval (fun q : CenterCoeffIndex (σ ⊕ Fin r) d ↦ (F q.1).coeff q.2.val))

omit [Fintype ι] in
theorem universalHomogeneousProjectionCut_specializes (d : ι → ℕ)
    (F : ι → MvPolynomial (σ ⊕ Fin r) k) (hF : ∀ i, (F i).IsHomogeneous (d i)) (i : ι) :
    map (homogeneousProjectionCoefficientSpecialization d F)
      (universalHomogeneousProjectionCut (k := k) (σ := σ) (r := r) d i) =
      sumAlgEquiv k σ (Fin r) (F i) := by
  unfold homogeneousProjectionCoefficientSpecialization universalHomogeneousProjectionCut
  rw [sumAlgEquiv_map_natural, universalCenterCut_specializes d F hF]

private theorem universalHomogeneousProjectionCut_degree (d : ι → ℕ) (i : ι) :
    (universalHomogeneousProjectionCut (k := k) (σ := σ) (r := r) d i).totalDegree ≤ d i := by
  have hh : (universalCenterCut (k := k) (σ := σ ⊕ Fin r) d i).IsHomogeneous (d i) := by
    classical
    unfold universalCenterCut
    change _ ∈ homogeneousSubmodule (σ ⊕ Fin r) _ (d i)
    apply Submodule.sum_mem
    intro j _
    exact isHomogeneous_monomial _ j.property
  exact (sumAlgEquiv_totalDegree_le _).trans hh.totalDegree_le

/-- A fixed profile of the universal top-layer minor gives one polynomial
family of exact relation columns. Every actual cut system in that open is
tested by substituting its original coefficients into this fixed family. -/
theorem exists_universal_homogeneousProjectionRelationColumns [DecidableEq σ] [DecidableEq ι]
    (d : ι → ℕ) (N : ℕ) (s : Finset (ι × (σ →₀ ℕ)))
    (hs : ∀ t ∈ s, t.2.degree + d t.1 = N+1)
    (e : s ≃ {a : σ →₀ ℕ // a.degree = N+1}) :
    let A := MvPolynomial (CenterCoeffIndex (σ ⊕ Fin r) d) k
    let R := MvPolynomial (Fin r) A
    let B := criticalLowMonomials σ N
    let U := universalHomogeneousProjectionCut (k := k) (σ := σ) (r := r) d
    let Δ := (Matrix.of fun (i j : s) ↦
      (homogeneousComponent (N+1) (monomial j.val.2 1 * U j.val.1)).coeff (e i).val).det
    ∃ (m : ℕ) (Z : Fin m → B → R),
      ∀ (F : ι → MvPolynomial (σ ⊕ Fin r) k) (_ : ∀ i, (F i).IsHomogeneous (d i)),
      ∀ {K : Type*} [Field K] [Algebra (MvPolynomial (Fin r) k) K],
      let P := homogeneousProjectionCoefficientSpecialization d F
      let g := (algebraMap (MvPolynomial (Fin r) k) K).comp P
      g Δ ≠ 0 →
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      ∀ y : B → K,
        (∑ j : B, y j • Ideal.Quotient.mk I (monomial j.val 1)) = 0 ↔
          y ∈ Submodule.span K (Set.range (fun t : Fin m ↦ fun j ↦
            algebraMap (MvPolynomial (Fin r) k) K (P (Z t j)))) := by
  classical
  intro A R B U Δ
  have : Finite (CenterCoeffIndex (σ ⊕ Fin r) d) := inferInstance
  obtain ⟨m,Z,hZ⟩ := exists_polynomial_lowMonomialRelations_on_minorOpen U d N
    (universalHomogeneousProjectionCut_degree d) s hs e
  refine ⟨m,Z,?_⟩
  intro F hF K _ _ P g hg I y
  have hh (i : ι) : map g (U i) = parameterFibreEquation (K := K) (F i) := by
    rw [show g = _ from rfl, ← MvPolynomial.map_map, universalHomogeneousProjectionCut_specializes d F hF]
    rfl
  have he : Ideal.span (Set.range (fun i ↦ map g (U i))) = I := by
    dsimp only [I]
    simp only [hh]
  have h := hZ g (isUnit_iff_ne_zero.mpr hg) y
  change (∑ j : B, y j • Ideal.Quotient.mk
    (Ideal.span (Set.range (fun i ↦ map g (U i)))) (monomial j.val 1)) = 0 ↔ _ at h
  rwa [he] at h

set_option backward.isDefEq.respectTransparency false in
/-- A spanning centre layer always selects one of the universal profiles
whose determinant survives substitution of the actual cut coefficients. -/
theorem exists_nonvanishing_universal_homogeneousProjectionMinor
    [DecidableEq σ] [DecidableEq ι]
    (F : ι → MvPolynomial (σ ⊕ Fin r) k) (d : ι → ℕ) (N : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous (d i))
    (hcenter : ∀ p : MvPolynomial σ k, p.IsHomogeneous (N+1) →
      p ∈ Ideal.span (Set.range (fun i ↦ homogeneousProjectionCenterCut (F i))))
    {K : Type*} [Field K] [Algebra (MvPolynomial (Fin r) k) K] :
    let U := universalHomogeneousProjectionCut (k := k) (σ := σ) (r := r) d
    let P := homogeneousProjectionCoefficientSpecialization d F
    let g := (algebraMap (MvPolynomial (Fin r) k) K).comp P
    ∃ (s : Finset (ι × (σ →₀ ℕ))) (e : s ≃ {a : σ →₀ ℕ // a.degree = N+1}),
      (∀ t ∈ s, t.2.degree + d t.1 = N+1) ∧
      g ((Matrix.of fun (i j : s) ↦
        (homogeneousComponent (N+1) (monomial j.val.2 1 * U j.val.1)).coeff (e i).val).det) ≠ 0 := by
  classical
  intro U P g
  let f (i : ι) := parameterFibreEquation (K := K) (F i)
  have hTop := homogeneousProjection_genericLayer_of_center (K := K) F d (N+1) hF hcenter
  obtain ⟨s,hs,hli,_,hcard⟩ := exists_critical_columns f d (N+1) hTop
  let c (j : s) := homogeneousComponent (N+1) (monomial j.val.2 (1 : K) * f j.val.1)
  have hsupp (i : s) : (↑(c i).support : Set (σ →₀ ℕ)) ⊆ {a | a.degree = N+1} := by
    intro a ha
    change a.degree = N+1
    rw [Finsupp.degree_eq_weight_one]
    exact homogeneousComponent_isHomogeneous _ _ (MvPolynomial.mem_support_iff.mp ha)
  obtain ⟨row,hrow,hdet⟩ := exists_coefficient_minor_of_support c hli _ hsupp
  let Ω := {a : σ →₀ ℕ // a.degree = N+1}
  let : Fintype Ω := Fintype.ofFinite _
  let frow (i : s) : Ω := ⟨row i,hrow i⟩
  have hInj : Function.Injective frow := fun i j h ↦ row.injective (congrArg Subtype.val h)
  have hc : Fintype.card s = Fintype.card Ω := by
    have hh := Module.finrank_eq_card_basis (TauCeti.homogeneousMonomialBasis (R := K) (σ := σ) (N+1))
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose] at hh
    exact (Fintype.card_coe s).trans (hcard.trans hh)
  let e := Equiv.ofBijective frow ((Fintype.bijective_iff_injective_and_card frow).mpr ⟨hInj,hc⟩)
  refine ⟨s,e,hs,?_⟩
  have hh (i : ι) : map g (U i) = f i := by
    rw [show g = _ from rfl, ← MvPolynomial.map_map, universalHomogeneousProjectionCut_specializes d F hF]
    rfl
  rw [g.map_det]
  have hMat : g.mapMatrix (Matrix.of fun (i j : s) ↦
      (homogeneousComponent (N+1) (monomial j.val.2 1 * U j.val.1)).coeff (e i).val) =
        Matrix.of (fun i j ↦ (c j).coeff (row i)) := by
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← coeff_map,
      map_homogeneousComponent,map_mul,map_monomial,map_one,hh]
    rfl
  rw [hMat]
  exact hdet
end GonalityDensity

#print axioms GonalityDensity.universalHomogeneousProjectionCut_specializes
#print axioms GonalityDensity.exists_universal_homogeneousProjectionRelationColumns

#print axioms GonalityDensity.exists_nonvanishing_universal_homogeneousProjectionMinor
