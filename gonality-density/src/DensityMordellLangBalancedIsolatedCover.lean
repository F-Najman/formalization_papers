import DensityMordellLangPowerSliceCoverBounds
import DensityMordellLangDeformedNormOrientation
import DensityMordellLangCoverChartTransfer
import DensityMordellLangOriginalIsolatedProjection

/-! # The entire balanced cover of an isolated intersection -/

namespace GonalityDensity

open MvPolynomial Finset Height
open scoped Polynomial TensorProduct Nat

variable {k : Type*} [Field k] [NumberField k] {r s : ℕ}

local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "E₀" => FractionRing K₀[X]
local notation "PolyBase" => MvPolynomial (Fin s) (FractionRing (MvPolynomial (Fin r) k))

private def coverCharpolyDivides {K R A T : Type*}
    [Field K] [CommRing R] [CommRing A] [CommRing T]
    [Algebra K R] [Algebra R A] [Algebra R T] [Algebra K A] [IsScalarTower K R A]
    (z : T) (D : Polynomial K) : Prop :=
  ∃ hV : Module.Finite K (A ⊗[R] T), letI := hV
    (Algebra.lmul K (A ⊗[R] T) ((1 : A) ⊗ₜ[R] z)).charpoly ∣ D

/-- Divisibility by the characteristic polynomial on the full power cover of
the local intersection, using the power algebra on the right tensor factor. -/
def LocalPowerCoverCharpolyDivides {K : Type*} [Field K] {s : ℕ}
    (p : Ideal (MvPolynomial (Fin s) K)) [p.IsPrime] (I : Ideal (MvPolynomial (Fin s) K))
    (v : Fin s) (a : Fin s → ℕ) (D : K[X]) : Prop :=
  @coverCharpolyDivides K (MvPolynomial (Fin s) K) (localCutQuotient p I) (MvPolynomial (Fin s) K)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (powerSliceAlgebra (k := K) (Equiv.refl (Fin s)) a) inferInstance inferInstance
    (MvPolynomial.X v) D

/-- The nonzero initial coefficient controls the characteristic polynomial
on the full inverse image of the local intersection under the balanced cover. -/
def HasBalancedIsolatedCoverEliminant
    (p : Ideal PolyBase) [p.IsPrime] (I : Ideal PolyBase)
    (v : Fin s) (a : Fin s → ℕ) (N : ℕ) (δ : Fin r → ℕ) (h : ℝ) (M : ℕ) : Prop :=
  ∃ D : MvPolynomial (Fin (r+1)) k, D ≠ 0 ∧
    LocalPowerCoverCharpolyDivides p I v a (normVariableMap (K := K₀) D) ∧
    (∀ ω, D.weightedTotalDegree ω ≤ deformedSliceDegreeBound (Fin s) N (sliceParameterWeight δ) ω) ∧
    D.logHeight ≤ deformedSliceInitialHeightBound k (Fin s) N h M

private theorem finite_dvd_of_cut_family_eq {E σ ι : Type*} [Field E]
    {g g' : ι → MvPolynomial σ E} (h : g = g') (v : σ) (D : E[X])
    [Module.Finite E (MvPolynomial σ E ⧸ Ideal.span (Set.range g))]
    (hd : (Algebra.lmul E (MvPolynomial σ E ⧸ Ideal.span (Set.range g))
      (Ideal.Quotient.mk (Ideal.span (Set.range g)) (MvPolynomial.X v))).charpoly ∣ D) :
    ∃ hF : Module.Finite E (MvPolynomial σ E ⧸ Ideal.span (Set.range g')), letI := hF
      (Algebra.lmul E (MvPolynomial σ E ⧸ Ideal.span (Set.range g'))
        (Ideal.Quotient.mk (Ideal.span (Set.range g')) (MvPolynomial.X v))).charpoly ∣ D := by
  subst g'
  exact ⟨inferInstance, hd⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem isolated_powerCover_charpoly_dvd_initial
    {K : Type*} [Field K] {s : ℕ}
    (f₀ : Fin s → MvPolynomial (Fin s) K)
    (p : Ideal (MvPolynomial (Fin s) K)) [p.IsMaximal]
    (hp : p ∈ (Ideal.span (Set.range f₀)).minimalPrimes)
    (a : Fin s → ℕ) (ha : ∀ i, 0 < a i)
    (G : Fin s → MvPolynomial (Fin s) K[X])
    (hG : ∀ i, MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (G i) =
      powerSliceHom (Equiv.refl (Fin s)) a (f₀ i)) (v : Fin s)
    [hFg : Module.Finite (FractionRing K[X]) (MvPolynomial (Fin s) (FractionRing K[X]) ⧸
      Ideal.span (Set.range fun j ↦ MvPolynomial.map (algebraMap K[X] (FractionRing K[X])) (G j)))]
    (D' : Polynomial (Polynomial K)) (hD' : D' ≠ 0)
    (hDdiv : let E := FractionRing K[X]
      let IE := Ideal.span (Set.range fun j ↦ MvPolynomial.map (algebraMap K[X] E) (G j))
      (Algebra.lmul E (MvPolynomial (Fin s) E ⧸ IE)
        (Ideal.Quotient.mk IE (MvPolynomial.X v))).charpoly ∣
        deformationParameterMap (algebraMap K[X] E Polynomial.X) D') :
    LocalPowerCoverCharpolyDivides p (Ideal.span (Set.range f₀)) v a D'.trailingCoeff := by
  classical
  let Poly := MvPolynomial (Fin s) K
  let I := Ideal.span (Set.range f₀)
  let baseAlg : Algebra K Poly := inferInstance
  let locAlg : Algebra Poly (Localization.AtPrime p) := inferInstance
  let locFieldAlg : Algebra K (Localization.AtPrime p) := inferInstance
  let locTower : IsScalarTower K Poly (Localization.AtPrime p) := inferInstance
  have hreg := (regular_cuts_at_isolated_point f₀ p hp).toIsWeaklyRegular
  have hsurj := isolated_cut_polynomials_surjective I p hp
  let hA : Module.Finite K (localCutQuotient p I) := finite_isolated_cut_algebra I p hp
  let coverAlg := powerSliceAlgebra (k := K) (Equiv.refl (Fin s)) a
  let coverTower : @IsScalarTower K Poly Poly
      (inferInstance : Algebra K Poly).toSMul coverAlg.toSMul
      (inferInstance : Algebra K Poly).toSMul :=
    @IsScalarTower.of_algebraMap_eq K Poly Poly _ _ _ _ coverAlg _
      (fun c ↦ ((powerSliceHom (k := K) (Equiv.refl (Fin s)) a).commutes c).symm)
  obtain ⟨hV,hχ⟩ := @finite_cover_chart_charpoly_dvd_initial
    K Poly (Localization.AtPrime p) (∀ i, Fin (a i))
    _ _ _ baseAlg locAlg locFieldAlg locTower _ s coverAlg coverTower
    (powerSliceBasis (k := K) (Equiv.refl (Fin s)) ha)
    f₀ G v hG hFg hreg hsurj hA D' hD' hDdiv
  exact ⟨hV,hχ⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first nonzero coefficient of the balanced critical minor contains
the whole local cover above the selected point. Only the local original
intersection is required to be finite. -/
theorem exists_balanced_isolated_coverEliminant_normalized
    (f : Fin s → MvPolynomial (Fin s ⊕ Fin r) k) (v : Fin s)
    (h₁ : ∀ i, ∃ d : (Fin s ⊕ Fin r) →₀ ℕ, (f i).coeff d = 1)
    (w : Fin s → ℕ) (L : ℕ) (δ : Fin r → ℕ)
    (hw : ∀ j, 0 < w j) (hL : ∀ j, w j ≤ L)
    (hdeg : ∀ i j, (f i).degreeOf (.inl j) ≤ w j)
    (hδ : ∀ i j, (f i).degreeOf (.inr j) ≤ δ j)
    (h : ℝ) (M : ℕ) (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, #(f i).support ≤ M)
    (p : Ideal PolyBase) [p.IsMaximal] :
    let f₀ := fun i ↦ parameterFibreEquation (K := K₀) (f i)
    let I := Ideal.span (Set.range f₀)
    let a := fun j ↦ sliceBalancingPower L (w j)
    p ∈ I.minimalPrimes →
    HasBalancedIsolatedCoverEliminant p I v a (balancedSliceCutoff (Fin s) L) δ h M := by
  classical
  intro f₀ I a hp
  let g (i : Fin s) := powerSliceFibrePullback a (f i)
  have ha (i : Fin s) : 0 < a i := (sliceBalancingPower_bounds (hw i) (hL i)).1
  let a' := Sum.elim a (fun _ : Fin r ↦ 1)
  have ha' (j : Fin s ⊕ Fin r) : 0 < a' j := by cases j <;> simp [a', ha]
  have hg₁ (i : Fin s) : ∃ d : (Fin s ⊕ Fin r) →₀ ℕ, (g i).coeff d = 1 := by
    obtain ⟨d,hd⟩ := h₁ i
    exact ⟨powerSliceExponentEmbedding (Equiv.refl _) ha' d,
      (powerSliceHom_coeff (Equiv.refl _) ha' (f i) d).trans hd⟩
  let d : Fin s → ℕ := fun _ ↦ 2 * Fintype.card (Fin s) * L
  have hd (i : Fin s) : (parameterFibreEquation (K := K₀) (g i)).totalDegree ≤ d i :=
    totalDegree_balancedPowerSliceFibrePullback_le (K := K₀) (f i) w L hw hL (hdeg i)
  have hgH (i : Fin s) : (g i).logHeight ≤ h :=
    (powerSliceFibrePullback_arithmetic a ha (f i)).2.1.le.trans (hH i)
  have hgm (i : Fin s) : #(g i).support ≤ M :=
    (powerSliceFibrePullback_arithmetic a ha (f i)).1.le.trans (hm i)
  have hgW (i : Fin s) (ω : Fin (r+1) → ℕ) :
      (g i).weightedTotalDegree (Sum.elim (0 : Fin s → ℕ) (ω ∘ Fin.succ)) ≤ sliceParameterWeight δ ω :=
    ((powerSliceFibrePullback_arithmetic a ha (f i)).2.2 (ω ∘ Fin.succ)).le.trans
      (weightedTotalDegree_parameters_le_sliceParameterWeight (f i) δ (hδ i) ω)
  let N := ∑ i, (d i - 1)
  have hN : N = balancedSliceCutoff (Fin s) L := by simp [d, N, balancedSliceCutoff]
  let := deformationParameterAlgebra (k := k) (r := r)
  obtain ⟨hF,scuts,row,_,_,_,hDdvd,hD₀,hDdeg,hDheight⟩ :=
    exists_deformed_criticalMinor_initial_bounds g v d hd hg₁ h M hgH hgm _ hgW
  let low := criticalLowMonomials (Fin s) N
  let P := projectionColumnEquations (expandedDiagonalCuts g d) v scuts low
  let D := (macaulayMatrix P row (Sum.elim (fun t : scuts ↦ t.val.2) (fun j : low ↦ j.val))).det
  let T := deformationPolynomial D
  let D₀ := T.coeff T.natTrailingDegree
  have hn : D ≠ 0 := by
    intro hz
    have hT : T = 0 := by
      change deformationPolynomial D = 0
      rw [hz]
      simp [deformationPolynomial]
    apply hD₀
    change T.coeff T.natTrailingDegree = 0
    rw [hT, Polynomial.coeff_zero]
  let D' := deformationNormPolynomial D
  have hD' : D' ≠ 0 := by
    intro hz
    have hh := deformationNormPolynomial_trailingCoeff D hn
    change D'.trailingCoeff = normVariableMap (K := K₀) D₀ at hh
    rw [hz, Polynomial.trailingCoeff_zero] at hh
    have hψ : Function.Injective (normVariableMap (k := k) (K := K₀) (n := r)) :=
      (Polynomial.map_injective _ (IsFractionRing.injective _ K₀)).comp (finSuccEquiv k r).injective
    exact hD₀ (hψ (hh.symm.trans (map_zero _).symm))
  let g₀ i := parameterFibreEquation (K := K₀) (g i)
  let G := diagonalDeformation g₀ d
  let aE i := parameterFibreEquation (K := E₀) (expandedDiagonalCuts g d i)
  let gE i := map (algebraMap K₀[X] E₀) (G i)
  have heq : aE = gE := funext (expandedDiagonalCuts_parameterFibreEquation g d)
  let : Module.Finite E₀ (MvPolynomial (Fin s) E₀ ⧸ Ideal.span (Set.range aE)) := hF
  obtain ⟨hFg, hDdiv⟩ := finite_dvd_of_cut_family_eq heq v (normVariableMap (K := E₀) D) hDdvd
  let : Module.Finite E₀ (MvPolynomial (Fin s) E₀ ⧸ Ideal.span (Set.range gE)) := hFg
  have hEv : deformationParameterMap (k := K₀) ((algebraMap K₀[X] E₀) Polynomial.X) D' =
      normVariableMap (K := E₀) D := deformationNormPolynomial_generic D
  have hG (i : Fin s) :
      MvPolynomial.map (Polynomial.evalRingHom (0 : K₀)) (G i) =
        powerSliceHom (Equiv.refl (Fin s)) a (f₀ i) :=
    (diagonalDeformation_eval_zero g₀ d i).trans (parameterFibreEquation_powerSliceFibrePullback a (f i))
  have hχ := isolated_powerCover_charpoly_dvd_initial f₀ p hp a ha G hG v D' hD'
    (by dsimp only; rw [hEv]; exact hDdiv)
  rw [show D'.trailingCoeff = normVariableMap (K := K₀) D₀ from
    deformationNormPolynomial_trailingCoeff D hn] at hχ
  refine ⟨D₀,hD₀,hχ,?_,?_⟩
  · intro ω
    rw [← hN]
    exact hDdeg ω
  · rw [← hN]
    exact hDheight

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The balanced local-cover eliminant uses the original cuts and their
rectangular degree and height budgets. -/
theorem exists_balanced_isolated_coverEliminant
    (f : Fin s → MvPolynomial (Fin s ⊕ Fin r) k) (v : Fin s)
    (w : Fin s → ℕ) (L : ℕ) (δ : Fin r → ℕ)
    (hw : ∀ j, 0 < w j) (hL : ∀ j, w j ≤ L)
    (hdeg : ∀ i j, (f i).degreeOf (.inl j) ≤ w j)
    (hδ : ∀ i j, (f i).degreeOf (.inr j) ≤ δ j)
    (h : ℝ) (M : ℕ) (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, #(f i).support ≤ M)
    (p : Ideal PolyBase) [p.IsMaximal] :
    let f₀ := fun i ↦ parameterFibreEquation (K := K₀) (f i)
    let I := Ideal.span (Set.range f₀)
    let a := fun j ↦ sliceBalancingPower L (w j)
    p ∈ I.minimalPrimes →
    HasBalancedIsolatedCoverEliminant p I v a (balancedSliceCutoff (Fin s) L) δ h M := by
  classical
  intro f₀ I a hp
  have hf₀ := cuts_ne_zero_of_expected_height f₀ p hp
    (by simpa only [Fintype.card_fin, Nat.card_fin] using MvPolynomial.height_eq_natCard_of_isMaximal p)
  have hf (i : Fin s) : f i ≠ 0 := by
    intro hi
    apply hf₀ i
    simp [f₀, hi, parameterFibreEquation]
  obtain ⟨g,hg,hs,hgw,hgh,_,hI⟩ := exists_normalized_sliceCuts f hf
  have hD (i : Fin s) (j : Fin s ⊕ Fin r) : (g i).degreeOf j = (f i).degreeOf j := by
    rw [← weightedTotalDegree_piSingle, ← weightedTotalDegree_piSingle]
    exact hgw i _
  have hp' : p ∈ (Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (g i)))).minimalPrimes := by
    rwa [hI]
  have hG := exists_balanced_isolated_coverEliminant_normalized g v hg w L δ hw hL
    (fun i j ↦ (hD i _).trans_le (hdeg i j))
    (fun i j ↦ (hD i _).trans_le (hδ i j)) h M
    (fun i ↦ (hgh i).trans_le (hH i))
    (fun i ↦ (congrArg Finset.card (hs i)).trans_le (hm i)) p hp'
  simpa only [hI] using hG

end GonalityDensity

#print axioms GonalityDensity.exists_balanced_isolated_coverEliminant_normalized

#print axioms GonalityDensity.exists_balanced_isolated_coverEliminant
