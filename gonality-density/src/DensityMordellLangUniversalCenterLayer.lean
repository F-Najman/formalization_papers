import DensityMordellLangHomogeneousProjectionLayer
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! # A uniform critical degree for empty homogeneous projection centres -/

namespace GonalityDensity

open MvPolynomial Finset Submodule
open scoped Matrix

private theorem exists_uniform_nonzero_witness {R : Type*} [CommRing R] [IsNoetherianRing R]
    (T : ℕ → Set R) :
    ∃ B, ∀ {K : Type*} [CommRing K] (f : R →+* K),
      (∃ n x, x ∈ T n ∧ f x ≠ 0) →
      ∃ n ≤ B, ∃ x ∈ T n, f x ≠ 0 := by
  classical
  let S : Set R := ⋃ n, T n
  let J := Ideal.span S
  obtain ⟨L,hLS,hEq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) S).mp
    (IsNoetherian.noetherian J)
  choose deg hDeg using fun l : L ↦ Set.mem_iUnion.mp (hLS l.property)
  refine ⟨univ.sup deg,?_⟩
  intro K _ f h
  by_contra! hz
  have hL : Ideal.span (↑L : Set R) ≤ RingHom.ker f := Ideal.span_le.mpr (fun x hx ↦ by
    let y : L := ⟨x,hx⟩
    exact hz (deg y) (le_sup (f := deg) (mem_univ y)) x (hDeg y))
  obtain ⟨n,x,hx,hf⟩ := h
  have hh : x ∈ Ideal.span (↑L : Set R) := by
    change x ∈ Submodule.span R (↑L : Set R)
    rw [← hEq]
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨n,hx⟩)
  exact hf (hL hh)

variable {k σ ι : Type*} [Field k] [Fintype σ] [Fintype ι]

private def FullCenterLayer (g : ι → MvPolynomial σ k) (N : ℕ) : Prop :=
  ∀ p : MvPolynomial σ k, p.IsHomogeneous N → p ∈ Ideal.span (Set.range g)

omit [Fintype ι] in
private theorem fullCenterLayer_iff (g : ι → MvPolynomial σ k) (N : ℕ) :
    FullCenterLayer g N ↔
      (Ideal.span (Set.range (X : σ → MvPolynomial σ k)))^N ≤ Ideal.span (Set.range g) := by
  let I := Ideal.span (Set.range g)
  constructor
  · intro h q hq
    obtain ⟨p,hp,rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous _ q).mp hq
    rw [p.as_sum,map_sum]
    apply I.sum_mem
    intro u hu
    have hu' : u.degree = N := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hu)
    have hm := h (monomial u 1) (isHomogeneous_monomial _ hu')
    rw [eval_monomial]
    apply I.mul_mem_left
    simpa [monomial_eq] using hm
  · intro h p hp
    apply h
    apply (Ideal.mem_span_pow_iff_exists_isHomogeneous _ p).mpr
    refine ⟨map C p,hp.map _,?_⟩
    rw [eval_map]
    exact aeval_X_left_apply p

omit [Fintype ι] in
private theorem fullCenterLayer_mono {g : ι → MvPolynomial σ k} {a b : ℕ}
    (h : a ≤ b) (ha : FullCenterLayer g a) : FullCenterLayer g b := by
  rw [fullCenterLayer_iff] at ha ⊢
  exact (Ideal.pow_le_pow_right h).trans ha

abbrev CenterCoeffIndex (σ : Type*) (d : ι → ℕ) := Σ i : ι, {s : σ →₀ ℕ // s.degree = d i}

noncomputable def universalCenterCut (d : ι → ℕ) (i : ι) :
    MvPolynomial σ (MvPolynomial (CenterCoeffIndex σ d) k) :=
  let : Fintype {s : σ →₀ ℕ // s.degree = d i} := Fintype.ofFinite _
  ∑ e : {s : σ →₀ ℕ // s.degree = d i}, monomial e.val (X ⟨i,e⟩)

omit [Fintype ι] in
theorem universalCenterCut_specializes
    (d : ι → ℕ) (g : ι → MvPolynomial σ k) (hg : ∀ i, (g i).IsHomogeneous (d i)) (i : ι) :
    map (eval (fun q : CenterCoeffIndex σ d ↦ (g q.1).coeff q.2.val)) (universalCenterCut d i) =
      g i := by
  classical
  unfold universalCenterCut
  simp only [map_sum, map_monomial, eval_X]
  ext a
  rw [coeff_sum]
  by_cases ha : a.degree = d i
  · rw [sum_eq_single (⟨a,ha⟩ : {s : σ →₀ ℕ // s.degree = d i})]
    · simp
    · intro z _ hz
      have h : (z : σ →₀ ℕ) ≠ a := fun h ↦ hz (Subtype.ext h)
      simp [coeff_monomial,h]
    · simp
  · have hh : (g i).coeff a = 0 := by
      by_contra h
      exact ha (by rw [Finsupp.degree_eq_weight_one]; exact hg i h)
    rw [hh]
    apply sum_eq_zero
    intro z _
    have h : (z : σ →₀ ℕ) ≠ a := fun h ↦ ha (h ▸ z.property)
    simp [coeff_monomial,h]

private noncomputable def centerMinor {R : Type*} [CommRing R] [DecidableEq ι] [DecidableEq σ] (g : ι → MvPolynomial σ R)
    (s : Finset (ι × (σ →₀ ℕ))) (row : s → σ →₀ ℕ) : R :=
  (Matrix.of fun (i j : s) ↦ (monomial j.val.2 1 * g j.val.1).coeff (row i)).det

omit [Fintype σ] [Fintype ι] in
private theorem map_centerMinor {R S : Type*} [CommRing R] [CommRing S]
    [DecidableEq ι] [DecidableEq σ]
    (f : R →+* S) (g : ι → MvPolynomial σ R)
    (s : Finset (ι × (σ →₀ ℕ))) (row : s → σ →₀ ℕ) :
    f (centerMinor g s row) = centerMinor (fun i ↦ map f (g i)) s row := by
  classical
  rw [centerMinor,centerMinor,f.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← coeff_map,
    map_mul, map_monomial, map_one]

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem fullCenterLayer_iff_minor [DecidableEq ι] [DecidableEq σ]
    (d : ι → ℕ) (g : ι → MvPolynomial σ k) (hg : ∀ i, (g i).IsHomogeneous (d i)) (N : ℕ) :
    FullCenterLayer g N ↔
      ∃ (s : Finset (ι × (σ →₀ ℕ))) (row : s → σ →₀ ℕ),
        (∀ t ∈ s, t.2.degree + d t.1 = N) ∧ s.card = (Fintype.card σ).multichoose N ∧
        centerMinor g s row ≠ 0 := by
  classical
  constructor
  · intro h
    have hh : ∀ p : MvPolynomial σ k, p.IsHomogeneous N →
        p ∈ Ideal.span (Set.range (fun i ↦ homogeneousComponent (d i) (g i))) := by
      intro p hp
      simpa only [homogeneousComponent_eq_self (hg _)] using (h p hp)
    obtain ⟨s,hs,hli,_,hcard⟩ := exists_critical_columns g d N hh
    let col (i : s) := monomial i.val.2 1 * g i.val.1
    have hc (i : s) : (col i).IsHomogeneous N :=
      (hs _ i.property) ▸ (isHomogeneous_monomial _ rfl).mul (hg _)
    have hli' : LinearIndependent k col := by
      have he : (fun t : s ↦ homogeneousComponent N (col t)) = col :=
        funext fun t ↦ homogeneousComponent_eq_self (hc t)
      change LinearIndependent k (fun t : s ↦ homogeneousComponent N (col t)) at hli
      rwa [he] at hli
    obtain ⟨row,_,hdet⟩ := exists_coefficient_minor_of_support col hli' Set.univ
      (fun _ _ _ ↦ Set.mem_univ _)
    refine ⟨s,(row : s → σ →₀ ℕ),hs,hcard,?_⟩
    exact hdet
  · rintro ⟨s,row,hs,hcard,hdet⟩ p hp
    let col (i : s) : homogeneousSubmodule σ k N :=
      ⟨monomial i.val.2 1 * g i.val.1,
        (hs _ i.property) ▸ (isHomogeneous_monomial _ rfl).mul (hg _)⟩
    have hli : LinearIndependent k col := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      let B := Matrix.of (fun i j : s ↦ ((col j).val).coeff (row i))
      have hB : B.det ≠ 0 := hdet
      have hzero : B *ᵥ c = 0 := by
        funext i
        let l := (lcoeff k (row i)).comp (homogeneousSubmodule σ k N).subtype
        have h := congrArg l hc
        rw [map_sum, map_zero] at h
        simp only [map_smul,smul_eq_mul] at h
        change ∑ j : s, B i j * c j = 0
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
        change B i j * c j = c j * B i j
        exact mul_comm _ _
      have hh := congrArg (fun c' ↦ B.adjugate *ᵥ c') hzero
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hh
      exact fun i ↦ (mul_eq_zero.mp (congrFun hh i)).resolve_left hB
    let b : Module.Basis s k (homogeneousSubmodule σ k N) :=
      basisOfLinearIndependentOfCardEqFinrank' col hli (by
        rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_coe]
        exact hcard)
    let I := Ideal.span (Set.range g)
    have he := congrArg Subtype.val (b.sum_repr (⟨p,hp⟩ : homogeneousSubmodule σ k N))
    change _ = p at he
    rw [← he, Submodule.coe_sum]
    apply I.sum_mem
    intro i _
    rw [Submodule.coe_smul]
    change (b.repr ⟨p,hp⟩ i) • ((b i).val) ∈ I
    rw [show b i = col i from congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' col hli _) i]
    rw [smul_eq_C_mul]
    exact I.mul_mem_left _ (I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self _)))

set_option maxHeartbeats 850000 in
/-- For fixed numbers of variables and cuts and fixed cut degrees there is
one layer bound for every system of homogeneous cuts with empty centre.
This uses Noetherianity of the polynomial coefficient space rather than
assuming a bound on the varying chart's Gröbner basis. -/
theorem exists_uniform_homogeneousCenterLayer [DecidableEq ι] [DecidableEq σ]
    (d : ι → ℕ) :
    ∃ B : ℕ, ∀ g : ι → MvPolynomial σ k, (∀ i, (g i).IsHomogeneous (d i)) →
      (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ≤ (Ideal.span (Set.range g)).radical →
      ∀ p : MvPolynomial σ k, p.IsHomogeneous (B+1) → p ∈ Ideal.span (Set.range g) := by
  classical
  let R := MvPolynomial (CenterCoeffIndex σ d) k
  let T (N : ℕ) : Set R := {D | ∃ (s : Finset (ι × (σ →₀ ℕ))) (row : s → σ →₀ ℕ),
    (∀ t ∈ s, t.2.degree + d t.1 = N) ∧ s.card = (Fintype.card σ).multichoose N ∧
    D = centerMinor (universalCenterCut d) s row}
  obtain ⟨B,hB⟩ := exists_uniform_nonzero_witness T
  refine ⟨B,?_⟩
  intro g hg hrad
  let e : R →+* k := eval (fun q : CenterCoeffIndex σ d ↦ (g q.1).coeff q.2.val)
  obtain ⟨N,hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (IsNoetherian.noetherian _)
  obtain ⟨s,row,hs,hcard,hdet⟩ := (fullCenterLayer_iff_minor d g hg N).mp
    ((fullCenterLayer_iff g N).mpr hN)
  have he (s : Finset (ι × (σ →₀ ℕ))) (row : s → σ →₀ ℕ) :
      e (centerMinor (universalCenterCut d) s row) = centerMinor g s row := by
    dsimp only [e]
    rw [map_centerMinor]
    simp only [universalCenterCut_specializes d g hg]
  obtain ⟨n,hn,D,hD,hnz⟩ := hB e
    ⟨N,_,⟨s,row,hs,hcard,rfl⟩,fun h ↦ hdet ((he s row).symm.trans h)⟩
  obtain ⟨s',row',hs',hc',rfl⟩ := hD
  have hFull := (fullCenterLayer_iff_minor d g hg n).mpr
    ⟨s',row',hs',hc',fun h ↦ hnz ((he s' row').trans h)⟩
  exact fullCenterLayer_mono (hn.trans (Nat.le_succ B)) hFull

/-- The uniform layer cutoff may depend only on a common degree cap,
even if the individual homogeneous degrees vary between systems. -/
theorem exists_uniform_homogeneousCenterLayer_of_degreeCap [DecidableEq ι] [DecidableEq σ]
    (D : ℕ) :
    ∃ B : ℕ, ∀ (g : ι → MvPolynomial σ k) (d : ι → ℕ),
      (∀ i, d i ≤ D) → (∀ i, (g i).IsHomogeneous (d i)) →
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.span (Set.range g)).radical →
      ∀ p : MvPolynomial σ k, p.IsHomogeneous (B+1) → p ∈ Ideal.span (Set.range g) := by
  classical
  choose B hB using fun d : ι → Fin (D+1) ↦
    exists_uniform_homogeneousCenterLayer (k := k) (σ := σ) (fun i ↦ (d i).val)
  refine ⟨univ.sup B,?_⟩
  intro g d hd hg hrad
  let d' (i : ι) : Fin (D+1) := ⟨d i, Nat.lt_succ_of_le (hd i)⟩
  have hFull : FullCenterLayer g (B d'+1) := hB d' g hg hrad
  exact fullCenterLayer_mono (Nat.succ_le_succ (le_sup (mem_univ d'))) hFull

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_homogeneousCenterLayer

#print axioms GonalityDensity.exists_uniform_homogeneousCenterLayer_of_degreeCap
