import DensityMordellLangDeformedIsolatedBounds

/-! # Uniform coordinate equations for the isolated closed points of a square cut -/

namespace GonalityDensity

open MvPolynomial Finset
open scoped Polynomial

private theorem component_charpoly_divisibility_of_cut_eq {E σ ι : Type*} [Field E]
    {f g : ι → MvPolynomial σ E} (h : f = g) (v : σ) (D : E[X])
    [Module.Finite E (MvPolynomial σ E ⧸ Ideal.span (Set.range f))]
    (hd : (Algebra.lmul E (MvPolynomial σ E ⧸ Ideal.span (Set.range f))
      (Ideal.Quotient.mk (Ideal.span (Set.range f)) (X v))).charpoly ∣ D) :
    ∃ hF : Module.Finite E (MvPolynomial σ E ⧸ Ideal.span (Set.range g)), letI := hF
      (Algebra.lmul E (MvPolynomial σ E ⧸ Ideal.span (Set.range g))
        (Ideal.Quotient.mk (Ideal.span (Set.range g)) (X v))).charpoly ∣ D := by
  subst g
  exact ⟨inferInstance, hd⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coordinateEquation_mem_of_local_charpoly_dvd {K σ : Type*} [Field K]
    (I p : Ideal (MvPolynomial σ K)) [p.IsMaximal] (hIp : I ≤ p) (v : σ) (D : K[X])
    [Module.Finite K ((Localization.AtPrime p) ⧸ I.map (algebraMap _ (Localization.AtPrime p)))]
    (hD :
      let Q := I.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))
      (Algebra.lmul K ((Localization.AtPrime p) ⧸ Q)
        (Ideal.Quotient.mk Q (algebraMap (MvPolynomial σ K) (Localization.AtPrime p) (X v)))).charpoly
          ∣ D) :
    Polynomial.aeval (X v : MvPolynomial σ K) D ∈ p := by
  let R := MvPolynomial σ K
  let L := Localization.AtPrime p
  let Q := I.map (algebraMap R L)
  let B := L ⧸ Q
  let π := (Ideal.Quotient.mkₐ K Q).comp (IsScalarTower.toAlgHom K R L)
  let z := π (X v)
  let : Module.Free K B := Module.Free.of_divisionRing K B
  have hc : Polynomial.aeval z (Algebra.lmul K B z).charpoly = 0 := by
    apply (Algebra.lmul_injective (R := K) (A := B))
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact LinearMap.aeval_self_charpoly _
  have hD₀ : Polynomial.aeval z D = 0 := by
    obtain ⟨H, hh⟩ := hD
    change D = (Algebra.lmul K B z).charpoly * H at hh
    rw [hh, map_mul, hc, zero_mul]
  have hzero : (algebraMap R L) (Polynomial.aeval (X v : R) D) ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (Polynomial.aeval (X v : R) D) = 0
    exact (Polynomial.aeval_algHom_apply π (X v) D).symm.trans hD₀
  have hz : (algebraMap R L) (Polynomial.aeval (X v : R) D) ∈ IsLocalRing.maximalIdeal L := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p L]
    exact Ideal.map_mono hIp hzero
  rw [← IsLocalization.AtPrime.under_maximalIdeal L p]
  exact hz

private def ComponentLocalCharpolyFactor {K : Type*} [Field K] {s : ℕ}
    (p : Ideal (MvPolynomial (Fin s) K)) [p.IsPrime]
    (J : Ideal (MvPolynomial (Fin s) K)) (v : Fin s) (D : Polynomial K) : Prop :=
  let B := localCutQuotient p J
  letI : CommRing B := inferInstanceAs (CommRing (localCutQuotient p J))
  letI : Algebra K B := inferInstanceAs (Algebra K (localCutQuotient p J))
  let z : B := Ideal.Quotient.mk (J.map (algebraMap (MvPolynomial (Fin s) K) (Localization.AtPrime p)))
    (algebraMap (MvPolynomial (Fin s) K) (Localization.AtPrime p) (MvPolynomial.X v))
  ∃ hFin : Module.Finite K B, letI := hFin
    (Algebra.lmul K B z).charpoly ∣ D

variable {k : Type*} [Field k] {s r : ℕ}

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "E₀" => FractionRing K₀[X]

private theorem normVariableMap_frac_injective_for_components :
    Function.Injective (normVariableMap (k := k) (K := K₀) (n := r)) :=
  (Polynomial.map_injective _ (IsFractionRing.injective _ K₀)).comp (finSuccEquiv k r).injective

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each coordinate of every isolated closed point of a square cut
satisfies a common nonzero univariate polynomial, bounded by the number
of low monomials of the deformed cut. The cut may have other components. -/
theorem exists_equation_for_all_isolated_maximalIdeals
    (f : Fin s → MvPolynomial (Fin s ⊕ Fin r) k) (v : Fin s) (d : Fin s → ℕ)
    (hd : ∀ i, (parameterFibreEquation (K := K₀) (f i)).totalDegree ≤ d i) :
    let a (i : Fin s) := parameterFibreEquation (K := K₀) (f i)
    let I := Ideal.span (Set.range a)
    let N := ∑ i, (d i - 1)
    ∃ D₀ : K₀[X], D₀ ≠ 0 ∧ D₀.natDegree ≤ (s + N).choose N ∧
      ∀ p : Ideal (MvPolynomial (Fin s) K₀), ∀ [p.IsMaximal],
        p ∈ I.minimalPrimes → Polynomial.aeval (X v : MvPolynomial (Fin s) K₀) D₀ ∈ p := by
  classical
  intro a I N
  let := deformationParameterAlgebra (k := k) (r := r)
  obtain ⟨hF,scuts,row,_,_,_,hn,hDdvd⟩ := exists_deformed_criticalLayer_minor f v d hd
  let low := criticalLowMonomials (Fin s) N
  let P := projectionColumnEquations (expandedDiagonalCuts f d) v scuts low
  let D := (macaulayMatrix P row (Sum.elim (fun t : scuts ↦ t.val.2) (fun j : low ↦ j.val))).det
  let T := deformationPolynomial D
  let D₀ := T.coeff T.natTrailingDegree
  let D' := deformationNormPolynomial D
  have hnD : D ≠ 0 := hn
  have hD₀ : D₀ ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr
    ((map_ne_zero_iff _ (finSuccEquiv k (r+1)).injective).mpr
      ((map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).mpr hnD))
  have hs : D'.trailingCoeff = normVariableMap (K := K₀) D₀ :=
    deformationNormPolynomial_trailingCoeff D hnD
  have hD₀' : normVariableMap (K := K₀) D₀ ≠ 0 :=
    (map_ne_zero_iff _ normVariableMap_frac_injective_for_components).mpr hD₀
  have hD' : D' ≠ 0 := Polynomial.trailingCoeff_ne_zero.mp (by rw [hs]; exact hD₀')
  have hDdeg : D.degreeOf 0 ≤ low.card := by
    apply (macaulay_det_degreeOf P row _ 0).trans
    have hl (t : scuts) : (P (.inl t)).degreeOf (.inr 0) = 0 := by
      by_contra hn
      obtain ⟨j, _, he⟩ := MvPolynomial.mem_vars_rename _ _
        (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn)
      cases j with
      | inl j => cases he
      | inr j => exact Fin.succ_ne_zero j (Sum.inr.inj he)
    have hr (j : low) : (P (.inr j)).degreeOf (.inr 0) ≤ 1 := by
      apply (degreeOf_sub_le _ _ _).trans
      simp [degreeOf_X]
    rw [Fintype.sum_sum_type]
    simp only [hl, Finset.sum_const_zero, zero_add]
    simpa using sum_le_sum (s := Finset.univ) (fun j _ ↦ hr j)
  have hD₀deg : D₀.degreeOf 0 ≤ D.degreeOf 0 := by
    let ρ := Equiv.swap (0 : Fin ((r+1)+1)) (Fin.succ 0)
    have hρ : ρ 0 = Fin.succ 0 := Equiv.swap_apply_left _ _
    have hh := degreeOf_coeff_finSuccEquiv (rename ρ D) 0 T.natTrailingDegree
    rwa [← hρ, degreeOf_rename_of_injective ρ.injective] at hh
  have hlow : low.card ≤ (s+N).choose N := by
    let incl : low ↪ (Fin s →₀ ℕ) := Function.Embedding.subtype _
    have hcard := card_le_choose_of_fibreDegreePool N incl
      (fun j ↦ (mem_criticalLowMonomials N _).mp j.property)
    simpa using hcard
  refine ⟨normVariableMap (K := K₀) D₀, hD₀', ?_, ?_⟩
  · change ((finSuccEquiv k r D₀).map (algebraMap (MvPolynomial (Fin r) k) K₀)).natDegree ≤ _
    exact Polynomial.natDegree_map_le.trans
      ((natDegree_finSuccEquiv D₀).le.trans (hD₀deg.trans (hDdeg.trans hlow)))
  · intro p hmax hp
    let : p.IsMaximal := hmax
    let g := diagonalDeformation a d
    let aE i := parameterFibreEquation (K := E₀) (expandedDiagonalCuts f d i)
    let gE i := map (algebraMap K₀[X] E₀) (g i)
    have heq : aE = gE := funext (expandedDiagonalCuts_parameterFibreEquation f d)
    let : Module.Finite E₀ (MvPolynomial (Fin s) E₀ ⧸ Ideal.span (Set.range aE)) := hF
    obtain ⟨hFg, hDdiv⟩ := component_charpoly_divisibility_of_cut_eq heq v
      (normVariableMap (K := E₀) D) hDdvd
    let : Module.Finite E₀ (MvPolynomial (Fin s) E₀ ⧸ Ideal.span (Set.range gE)) := hFg
    have hEv : deformationParameterMap (k := K₀) ((algebraMap K₀[X] E₀) Polynomial.X) D' =
        normVariableMap (K := E₀) D := deformationNormPolynomial_generic D
    have ha₀ : (fun i ↦ MvPolynomial.map (Polynomial.evalRingHom (0 : K₀)) (g i)) = a :=
      funext (diagonalDeformation_eval_zero a d)
    have hp' : p ∈ (Ideal.span (Set.range (fun i ↦
        MvPolynomial.map (Polynomial.evalRingHom (0 : K₀)) (g i)))).minimalPrimes := by
      rwa [ha₀]
    have hlocal := isolated_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts
      g v p hp' D' hD' (by rw [hEv]; exact hDdiv)
    have hfac : ComponentLocalCharpolyFactor p
        (Ideal.span (Set.range (fun i ↦ MvPolynomial.map (Polynomial.evalRingHom (0 : K₀)) (g i))))
        v D'.trailingCoeff := hlocal.2
    rw [ha₀] at hfac
    obtain ⟨hFin, hχ⟩ := hfac
    let B := localCutQuotient p I
    change Module.Finite K₀ B at hFin
    let : Module.Finite K₀ B := hFin
    exact coordinateEquation_mem_of_local_charpoly_dvd I p hp.le v _ (by rw [← hs]; exact hχ)

end GonalityDensity

#print axioms GonalityDensity.exists_equation_for_all_isolated_maximalIdeals
