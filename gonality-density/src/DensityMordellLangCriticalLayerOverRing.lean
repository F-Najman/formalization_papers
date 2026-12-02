import DensityMordellLangCriticalLayer
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Border spanning over the universal coefficient ring -/

namespace GonalityDensity

open MvPolynomial Finset Submodule
open scoped Matrix
variable {K σ ι : Type*} [CommRing K] [Fintype ι]

/-- Subtracting a polynomial with the same highest layer lowers the degree
by at least one, including when the two polynomials agree. -/
theorem totalDegree_le_of_succ_component_zero_overRing {p : MvPolynomial σ K} {N : ℕ}
    (hp : p.totalDegree ≤ N+1) (hc : homogeneousComponent (N+1) p = 0) : p.totalDegree ≤ N := by
  by_contra hn
  have he : p.totalDegree = N+1 := by omega
  by_cases hz : p = 0
  · simp [hz] at hn
  · exact homogeneousComponent_totalDegree_ne_zero p hz (he ▸ hc)

omit [Fintype ι] in
theorem monomial_span_of_totalDegree_le_overRing (N : ℕ) {p : MvPolynomial σ K} (hp : p.totalDegree ≤ N) :
    p ∈ Submodule.span K ((fun u : σ →₀ ℕ ↦ monomial u (1 : K)) '' {u | u.degree ≤ N}) := by
  classical
  rw [p.as_sum]
  apply sum_mem
  intro u hu
  have hud : u.degree ≤ N := (le_totalDegree hu).trans hp
  have hm := Submodule.subset_span (R := K)
    (Set.mem_image_of_mem (fun u : σ →₀ ℕ ↦ monomial u (1 : K)) (show u ∈ {u : σ →₀ ℕ | u.degree ≤ N} from hud))
  simpa only [smul_monomial, smul_eq_mul, mul_one] using
    (Submodule.smul_mem _ (p.coeff u) hm)

omit [Fintype ι] in
/-- After subtracting a linear combination of the selected shifted cuts, a polynomial
of degree at most N+1 is a linear combination of the monomials of degree at most N. -/
theorem criticalLayer_decomposition_overRing [Finite σ] (f : ι → MvPolynomial σ K) (d : ι → ℕ)
    (N : ℕ) (hd : ∀ i, (f i).totalDegree ≤ d i) (s : Finset (ι × (σ →₀ ℕ)))
    (hs : ∀ t ∈ s, t.2.degree + d t.1 = N+1) :
    let col (t : s) := monomial t.val.2 1 * f t.val.1
    let B := criticalLowMonomials σ N
    Submodule.span K (Set.range (fun t ↦ homogeneousComponent (N+1) (col t))) = homogeneousSubmodule σ K (N+1) →
    ∀ p : MvPolynomial σ K, p.totalDegree ≤ N+1 →
    ∃ (a : s → K) (b : B → K), p = (∑ i, a i • col i) + ∑ j : B, b j • monomial j.val 1 := by
  classical
  intro col B hspan p hp
  have htop : homogeneousComponent (N+1) p ∈ Submodule.span K (Set.range (fun t ↦ homogeneousComponent (N+1) (col t))) :=
    hspan ▸ homogeneousComponent_isHomogeneous _ _
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp htop
  let l := ∑ i, a i • col i
  have hl : l.totalDegree ≤ N+1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans
      ((Nat.add_le_add (totalDegree_monomial_le _ _) (hd _)).trans (hs _ i.property).le))
  have hr : (p-l).totalDegree ≤ N := by
    apply totalDegree_le_of_succ_component_zero_overRing
    · simpa only [sub_eq_add_neg, totalDegree_neg] using
        (totalDegree_add p (-l)).trans (max_le hp (by simpa using hl))
    · simp only [map_sub, l, map_sum, map_smul, ha, sub_self]
  have hlo := monomial_span_of_totalDegree_le_overRing (K := K) N hr
  have he : (↑B : Set (σ →₀ ℕ)) = {u | u.degree ≤ N} := Set.Finite.coe_toFinset _
  have himg : (fun u : σ →₀ ℕ ↦ monomial u (1 : K)) '' {u | u.degree ≤ N} =
      Set.range (fun j : B ↦ monomial j.val (1 : K)) := by
    rw [← he]
    exact Set.image_eq_range (fun u : σ →₀ ℕ ↦ monomial u (1 : K)) (↑B : Set (σ →₀ ℕ))
  rw [himg] at hlo
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hlo
  exact ⟨a,b,by change p = l + _; rw [hb]; abel⟩

omit [Fintype ι] in
/-- Stable border reduction makes the low monomials span the entire affine quotient. -/
theorem lowMonomials_span_quotient_of_layer_overRing [Finite σ] (f : ι → MvPolynomial σ K)
    (N : ℕ) (s : Finset (ι × (σ →₀ ℕ))) :
    let I := Ideal.span (Set.range f)
    let B := criticalLowMonomials σ N
    let col (t : s) := monomial t.val.2 1 * f t.val.1
    (∀ p : MvPolynomial σ K, p.totalDegree ≤ N+1 →
      ∃ (a : s → K) (b : B → K), p = (∑ i, a i • col i) + ∑ j : B, b j • monomial j.val 1) →
    Submodule.span K (Set.range (fun j : B ↦ Ideal.Quotient.mk I (monomial j.val 1))) = ⊤ := by
  classical
  intro I B col hred
  let π := Ideal.Quotient.mkₐ K I
  let V := Submodule.span K (Set.range (fun j : B ↦ π (monomial j.val 1)))
  have hz (i : s) : π (col i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i.val.1)))
  have hlow (p : MvPolynomial σ K) (hp : p.totalDegree ≤ N+1) : π p ∈ V := by
    obtain ⟨a,b,he⟩ := hred p hp
    rw [he]
    simp only [map_add, map_sum, map_smul, hz, smul_zero, sum_const_zero, zero_add]
    exact V.sum_mem (fun j _ ↦ V.smul_mem _ (Submodule.subset_span (Set.mem_range_self j)))
  have hstable (z : σ) (x : MvPolynomial σ K ⧸ I) (hx : x ∈ V) : x * π (X z) ∈ V := by
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      rw [← map_mul]
      apply hlow
      have hj := (mem_criticalLowMonomials N j.val).mp j.property
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (by exact (totalDegree_monomial_le _ _).trans hj)
        (by simp))
    | zero => simpa only [zero_mul] using V.zero_mem
    | add a b _ _ ha hb => simpa only [add_mul] using V.add_mem ha hb
    | smul a b _ hb => simpa only [smul_mul_assoc] using V.smul_mem a hb
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  change π p ∈ V
  induction p using MvPolynomial.induction_on with
  | C a => exact hlow _ (by simp)
  | add p q hp hq => simpa only [map_add] using V.add_mem hp hq
  | mul_X p j hp => simpa only [map_mul] using hstable j _ hp


section UnitMinor

variable {R : Type*} [CommRing R] {σ ι : Type*}
  [Finite σ] [DecidableEq σ] [DecidableEq ι]

/-- A unit determinant of the top coefficient matrix yields a basis of
the full homogeneous layer over the coefficient ring. -/
theorem criticalLayer_span_of_isUnit_minor_overRing
    (F : ι → MvPolynomial σ R) (N : ℕ) (s : Finset (ι × (σ →₀ ℕ)))
    (e : s ≃ {a : σ →₀ ℕ // a.degree = N+1})
    (hdet : IsUnit ((Matrix.of fun (i j : s) ↦
      (homogeneousComponent (N+1) (monomial j.val.2 1 * F j.val.1)).coeff (e i).val)).det) :
    Submodule.span R (Set.range (fun j : s ↦ homogeneousComponent (N+1)
      (monomial j.val.2 1 * F j.val.1))) = homogeneousSubmodule σ R (N+1) := by
  classical
  let c (j : s) := homogeneousComponent (N+1) (monomial j.val.2 (1 : R) * F j.val.1)
  let A : Matrix s s R := Matrix.of fun i j ↦ (c j).coeff (e i).val
  have hc (j : s) : (c j).IsHomogeneous (N+1) := homogeneousComponent_isHomogeneous _ _
  apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hc j)) ?_
  intro p hp
  let b (i : s) := p.coeff (e i).val
  let v : s → R := (↑(hdet.unit⁻¹) : R) • A.cramer b
  have hv : A *ᵥ v = b := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul]
    have hu : (↑(hdet.unit⁻¹) : R) * A.det = 1 := by
      have hSpec : (hdet.unit : R) = A.det := hdet.unit_spec
      exact (congrArg (fun a : R ↦ (↑(hdet.unit⁻¹) : R) * a) hSpec).symm.trans
        hdet.unit.inv_mul
    rw [hu, one_smul]
  have hp' : p = ∑ j : s, v j • c j := by
    ext a
    by_cases ha : a.degree = N+1
    · obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
      have hh := congrFun hv i
      have hi' : (e i).val = a := congrArg Subtype.val hi
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b, hi'] at hh
      simp only [coeff_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      exact hh.symm.trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    · have hzero (q : MvPolynomial σ R) (hq : q.IsHomogeneous (N+1)) :
          q.coeff a = 0 := by
        by_contra hn
        apply ha
        rw [Finsupp.degree_eq_weight_one]
        exact hq hn
      rw [hzero p hp]
      simp only [coeff_sum, AddMonoidAlgebra.coeff_smul_apply, hzero _ (hc _),
        smul_zero, sum_const_zero]
  rw [hp']
  exact Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j)))

end UnitMinor
end GonalityDensity

#print axioms GonalityDensity.criticalLayer_decomposition_overRing
#print axioms GonalityDensity.lowMonomials_span_quotient_of_layer_overRing

#print axioms GonalityDensity.criticalLayer_span_of_isUnit_minor_overRing
