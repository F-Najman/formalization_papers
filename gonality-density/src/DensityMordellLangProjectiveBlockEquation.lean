import DensityMordellLangProjectiveZeroLocus
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.NumberTheory.Height.MvPolynomial

/-! # Homogeneous equations for one standard affine block -/

open AlgebraicGeometry CategoryTheory

namespace GonalityDensity

open MvPolynomial TauCeti

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {n d : ℕ}

/-- In a standard chart dehomogenization preserves the complete set of nonzero coefficient
values of a homogeneous polynomial, hence its projective coefficient height. -/
theorem logHeight_dehomogenize_of_isHomogeneous [Height.AdmissibleAbsValues k]
    (i : Fin (n+1)) {H : MvPolynomial (Fin (n+1)) k} (hH : H.IsHomogeneous d) :
    (dehomogenize i H).logHeight = H.logHeight := by
  classical
  apply le_antisymm
  · apply logHeight_le_of_forall_exists_coeff_eq
    intro t ht
    have htdeg : t.degree ≤ d := (le_totalDegree ht).trans
      ((totalDegree_dehomogenize_le i H).trans (hH.totalDegree_le))
    let s : Fin (n+1) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (i.insertNth (d - t.degree) (fun j ↦ t j))
    have hs0 : s i = d - t.degree := by
      change (Fin.insertNth (α := fun _ ↦ ℕ) i (d - t.degree) (fun j ↦ t j)) i = _
      simp
    have hsj (j : Fin n) : s (i.succAbove j) = t j := by
      change (Fin.insertNth (α := fun _ ↦ ℕ) i (d - t.degree) (fun j ↦ t j)) (i.succAbove j) = _
      simp
    have hs : s.degree = d := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succAbove _ i, hs0]
      simp_rw [hsj]
      rw [← Finsupp.degree_eq_sum, Nat.sub_add_cancel htdeg]
    have hBack : Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove) = t := by
      ext j
      exact hsj j
    exact ⟨s, hBack ▸ coeff_dehomogenize_of_isHomogeneous hH i hs⟩
  · apply logHeight_le_of_forall_exists_coeff_eq
    intro s hs
    have hdeg : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hH (MvPolynomial.mem_support_iff.mp hs)
    exact ⟨Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove),
      (coeff_dehomogenize_of_isHomogeneous hH i hdeg).symm⟩

/-- Homogenization in any chosen standard chart preserves coefficient height.
At the affine polynomial's exact degree it also preserves total degree. -/
theorem exists_projectiveBlock_homogeneous_equation [Height.AdmissibleAbsValues k]
    (i : Fin (n+1)) (Q : MvPolynomial (Fin n) k) (hQ : Q ≠ 0) :
    ∃ H : MvPolynomial (Fin (n+1)) k, H.IsHomogeneous Q.totalDegree ∧
      H.totalDegree = Q.totalDegree ∧ H.logHeight = Q.logHeight ∧ dehomogenize i H = Q := by
  obtain ⟨H, hH, hQH⟩ := exists_isHomogeneous_dehomogenize_eq i (p := Q) le_rfl
  have hH₀ : H ≠ 0 := by
    intro he
    exact hQ (by simpa [he] using hQH.symm)
  exact ⟨H, hH, hH.totalDegree hH₀,
    (logHeight_dehomogenize_of_isHomogeneous i hH).symm.trans (congrArg logHeight hQH), hQH⟩

/-- Evaluating the projective equation over any extension field agrees with the affine
equation at the coordinate ratios up to the invertible chart factor. -/
theorem aeval_dehomogenize_coordinate_ratios (i : Fin (n+1))
    {H : MvPolynomial (Fin (n+1)) k} (hH : H.IsHomogeneous d)
    (a : Fin (n+1) → L) (ha : a i ≠ 0) :
    aeval (fun j ↦ a (i.succAbove j) / a i) (dehomogenize i H) =
      (a i)⁻¹ ^ d * aeval a H := by
  have h := eval_dehomogenize_div i (hH.map (algebraMap k L)) a ha
  rw [← map_dehomogenize, eval_map, eval_map] at h
  exact h

/-- A point in a standard chart is on the projective equation exactly when its affine
coordinate ratios annihilate the chart polynomial. -/
theorem aeval_projectiveBlock_eq_zero_iff (i : Fin (n+1))
    {H : MvPolynomial (Fin (n+1)) k} (hH : H.IsHomogeneous d)
    (a : Fin (n+1) → L) (ha : a i ≠ 0) :
    aeval a H = 0 ↔ aeval (fun j ↦ a (i.succAbove j) / a i) (dehomogenize i H) = 0 := by
  rw [aeval_dehomogenize_coordinate_ratios i hH a ha, mul_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.resolve_left (pow_ne_zero _ (inv_ne_zero ha))⟩

section Cut

variable {K E : Type} [Field K] [Field E] [Algebra K E]

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "HGr" => MvPolynomial.homogeneousSubmodule (Fin (n+1)) K
local notation "P" => Proj HGr

/-- The pullback of a positive-degree homogeneous equation gives a proper actual closed cut
as soon as an extension-field point in the chart has nonzero affine evaluation. -/
theorem exists_projectiveBlock_proper_closed_cut
    {X : Scheme.{0}} (f : X ⟶ P) (i : Fin (n+1))
    {H : MvPolynomial (Fin (n+1)) K} (hH : H.IsHomogeneous d) (hd : 0 < d)
    (s : Spec (.of E) ⟶ X) (a : Fin (n+1) → E) (ha : a i ≠ 0)
    (hCoord : s ≫ f = polynomialProjectivePointOver (k := K) a
      (fun hh ↦ ha (congrFun hh i)))
    (hQ : aeval (fun j ↦ a (i.succAbove j) / a i) (dehomogenize i H) ≠ 0) :
    ∃ (Y : Scheme.{0}) (j : Y ⟶ X), IsClosedImmersion j ∧
      Set.range j = (f ⁻¹' (Proj.basicOpen HGr H : Set P))ᶜ ∧
      s (IsLocalRing.closedPoint E) ∉ Set.range j := by
  let Z : Set X := (f ⁻¹' (Proj.basicOpen HGr H : Set P))ᶜ
  have hZ : IsClosed Z := ((Proj.basicOpen HGr H).isOpen.preimage f.continuous).isClosed_compl
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨Z,hZ⟩
  have hr : Set.range I.subschemeι = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨I.subscheme, I.subschemeι, inferInstance, hr, ?_⟩
  have hNonzero : aeval a H ≠ 0 :=
    fun hz ↦ hQ ((aeval_projectiveBlock_eq_zero_iff i hH a ha).mp hz)
  have hOpen : (s ≫ f) (IsLocalRing.closedPoint E) ∈ Proj.basicOpen HGr H := by
    rw [hCoord]
    exact (polynomialProjectivePointOver_mem_basicOpen_iff _ _ hd hH).mpr hNonzero
  rw [hr]
  exact fun hz ↦ hz hOpen

end Cut
end GonalityDensity

#print axioms GonalityDensity.exists_projectiveBlock_homogeneous_equation
#print axioms GonalityDensity.aeval_dehomogenize_coordinate_ratios
#print axioms GonalityDensity.aeval_projectiveBlock_eq_zero_iff
#print axioms GonalityDensity.exists_projectiveBlock_proper_closed_cut
