import DensityMordellLangPolynomialPresentation
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! # The critical homogeneous layer of an affine polynomial system -/

namespace GonalityDensity

open MvPolynomial Finset Submodule
variable {K σ ι : Type*} [Field K] [Fintype ι]

/-- At the critical degree the original cuts need shifts only up to the
complementary degree. Their highest components span the entire layer when
the ideal of highest forms contains that homogeneous piece. -/
theorem criticalLayer_span {D : ℕ} (f : ι → MvPolynomial σ K) (d : ι → ℕ)
    (h : ∀ p : MvPolynomial σ K, p.IsHomogeneous D →
      p ∈ Ideal.span (Set.range (fun i ↦ homogeneousComponent (d i) (f i)))) :
    let S := {t : ι × (σ →₀ ℕ) | t.2.degree + d t.1 = D}
    let col (t : ι × (σ →₀ ℕ)) := monomial t.2 1 * f t.1
    homogeneousSubmodule σ K D = Submodule.span K ((fun t ↦ homogeneousComponent D (col t)) '' S) := by
  classical
  intro S col
  apply le_antisymm _ (Submodule.span_le.mpr ?_)
  · intro p hp
    obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp (h p hp)
    rw [← homogeneousComponent_eq_self hp, ← ha, map_sum]
    apply sum_mem
    intro i _
    rw [(homogeneousComponent_isHomogeneous _ _).homogeneousComponent_mul_right]
    split_ifs with hle
    · rw [homogeneousComponent_apply, Finset.sum_mul]
      apply sum_mem
      intro u hu
      have hud := (mem_filter.mp hu).2
      have hsum : u.degree + d i = D := by omega
      have he : homogeneousComponent D (col (i,u)) = monomial u 1 * homogeneousComponent (d i) (f i) := by
        dsimp only [col]
        rw [mul_comm, (isHomogeneous_monomial (1 : K) (show u.degree = u.degree from rfl)).homogeneousComponent_mul_right,
          if_pos (by omega), show D-u.degree = d i by omega, mul_comm]
      have hmem := Submodule.subset_span (R := K)
        (Set.mem_image_of_mem (fun t ↦ homogeneousComponent D (col t)) (show (i,u) ∈ S from hsum))
      rw [he] at hmem
      simpa only [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one] using
        (Submodule.smul_mem _ ((a i).coeff u) hmem)
    · exact zero_mem _
  · rintro _ ⟨t,_,rfl⟩
    exact homogeneousComponent_isHomogeneous _ _

/-- Subtracting a polynomial with the same highest layer lowers the degree
by at least one, including when the two polynomials agree. -/
theorem totalDegree_le_of_succ_component_zero {p : MvPolynomial σ K} {N : ℕ}
    (hp : p.totalDegree ≤ N+1) (hc : homogeneousComponent (N+1) p = 0) : p.totalDegree ≤ N := by
  by_contra hn
  have he : p.totalDegree = N+1 := by omega
  by_cases hz : p = 0
  · simp [hz] at hn
  · exact homogeneousComponent_totalDegree_ne_zero p hz (he ▸ hc)

omit [Fintype ι] in
theorem monomial_span_of_totalDegree_le (N : ℕ) {p : MvPolynomial σ K} (hp : p.totalDegree ≤ N) :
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

/-- Select independent columns for the top layer; their number is the dimension
of that homogeneous piece, irrespective of how many original cuts are available. -/
theorem exists_critical_columns [Fintype σ] (f : ι → MvPolynomial σ K) (d : ι → ℕ) (D : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.IsHomogeneous D →
      p ∈ Ideal.span (Set.range (fun i ↦ homogeneousComponent (d i) (f i)))) :
    let col (t : ι × (σ →₀ ℕ)) := monomial t.2 1 * f t.1
    let top (t : ι × (σ →₀ ℕ)) := homogeneousComponent D (col t)
    ∃ s : Finset (ι × (σ →₀ ℕ)), (∀ t ∈ s, t.2.degree + d t.1 = D) ∧
      LinearIndependent K (fun t : s ↦ top t.val) ∧
      Submodule.span K (Set.range (fun t : s ↦ top t.val)) = homogeneousSubmodule σ K D ∧
      s.card = (Fintype.card σ).multichoose D := by
  classical
  intro col top
  let S := {t : ι × (σ →₀ ℕ) | t.2.degree + d t.1 = D}
  have hS : S.Finite := (Set.finite_univ.prod (Finsupp.finite_of_degree_le D)).subset
    (fun t ht ↦ ⟨Set.mem_univ _, Nat.le.intro (by exact ht : t.2.degree + d t.1 = D)⟩)
  obtain ⟨b,hb,_,hspan,hind⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K top) (Set.empty_subset S)
  let s := (hS.subset hb).toFinset
  have hs : (↑s : Set _) = b := Set.Finite.coe_toFinset _
  have hli : LinearIndependent K (fun t : s ↦ top t.val) := by
    change LinearIndepOn K top (↑s : Set _)
    rwa [hs]
  have hsp : Submodule.span K (Set.range (fun t : s ↦ top t.val)) = homogeneousSubmodule σ K D := by
    have hr : Set.range (fun t : s ↦ top t.val) = top '' (↑s : Set _) := (Set.image_eq_range top (↑s : Set _)).symm
    rw [hr, hs, criticalLayer_span f d h]
    exact le_antisymm (Submodule.span_mono (Set.image_mono hb)) (Submodule.span_le.mpr hspan)
  refine ⟨s,fun t ht ↦ hb (hs ▸ ht),hli,hsp,?_⟩
  have hcard := finrank_span_eq_card hli
  rw [hsp, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_coe] at hcard
  exact hcard.symm

/-- All monomials up to degree N, including the constant monomial. -/
noncomputable def criticalLowMonomials (σ : Type*) [Finite σ] (N : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) N).toFinset

@[simp] theorem mem_criticalLowMonomials [Finite σ] (N : ℕ) (u : σ →₀ ℕ) :
    u ∈ criticalLowMonomials σ N ↔ u.degree ≤ N := Set.Finite.mem_toFinset _

/-- After subtracting a linear combination of the selected shifted cuts, a polynomial
of degree at most N+1 is a linear combination of the monomials of degree at most N. -/
theorem criticalLayer_decomposition [Finite σ] (f : ι → MvPolynomial σ K) (d : ι → ℕ)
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
    apply totalDegree_le_of_succ_component_zero
    · simpa only [sub_eq_add_neg, totalDegree_neg] using
        (totalDegree_add p (-l)).trans (max_le hp (by simpa using hl))
    · simp only [map_sub, l, map_sum, map_smul, ha, sub_self]
  have hlo := monomial_span_of_totalDegree_le (K := K) N hr
  have he : (↑B : Set (σ →₀ ℕ)) = {u | u.degree ≤ N} := Set.Finite.coe_toFinset _
  have himg : (fun u : σ →₀ ℕ ↦ monomial u (1 : K)) '' {u | u.degree ≤ N} =
      Set.range (fun j : B ↦ monomial j.val (1 : K)) := by
    rw [← he]
    exact Set.image_eq_range (fun u : σ →₀ ℕ ↦ monomial u (1 : K)) (↑B : Set (σ →₀ ℕ))
  rw [himg] at hlo
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hlo
  exact ⟨a,b,by change p = l + _; rw [hb]; abel⟩

/-- In a layer decomposition, the lifted top columns are independent of all
low monomials, even when the latter cease to be independent in the quotient. -/
theorem criticalLayer_joint_independent {α : Type*} [Fintype α] [Finite σ]
    (N : ℕ) (g : α → MvPolynomial σ K)
    (hi : LinearIndependent K (fun t ↦ homogeneousComponent (N+1) (g t))) :
    let B := criticalLowMonomials σ N
    LinearIndependent K (Sum.elim g (fun j : B ↦ monomial j.val 1)) := by
  classical
  intro B
  have hz (j : B) : homogeneousComponent (N+1) (monomial j.val (1 : K)) = 0 :=
    homogeneousComponent_eq_zero _ _ (by
      have hh := (mem_criticalLowMonomials N j.val).mp j.property
      exact Nat.lt_succ_of_le ((totalDegree_monomial_le _ _).trans hh))
  have hl : LinearIndependent K (fun j : B ↦ monomial j.val (1 : K)) :=
    (basisMonomials σ K).linearIndependent.comp (fun j : B ↦ j.val) Subtype.val_injective
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have hhi := congrArg (homogeneousComponent (N+1) (σ := σ) (R := K)) hc
  simp only [map_add, map_sum, map_smul, hz, smul_zero, sum_const_zero, add_zero, map_zero] at hhi
  have hc₁ := Fintype.linearIndependent_iff.mp hi (fun t ↦ c (Sum.inl t)) hhi
  simp only [hc₁, zero_smul, sum_const_zero, zero_add] at hc
  have hc₂ := Fintype.linearIndependent_iff.mp hl (fun t ↦ c (Sum.inr t)) hc
  rintro (a | b)
  · exact hc₁ a
  · exact hc₂ b

/-- Stable border reduction makes the low monomials span the entire affine quotient. -/
theorem lowMonomials_span_quotient_of_layer [Finite σ] (f : ι → MvPolynomial σ K)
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

end GonalityDensity

#print axioms GonalityDensity.criticalLayer_span
