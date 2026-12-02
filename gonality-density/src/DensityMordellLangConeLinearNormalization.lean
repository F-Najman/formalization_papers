import DensityMordellLangGradedFiniteProjection
import Mathlib.RingTheory.GradedAlgebra.Radical
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.MvPolynomial.Ideal

/-! # Optimal-dimension bounded normalization on a standard graded cone -/

namespace GonalityDensity

open Finset DirectSum

variable {k A σ : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  [IsNoetherianRing A] [Fintype σ] (G : ℕ → Submodule k A) [GradedAlgebra G]

private abbrev belowVertex (I J : Ideal A) :=
  {p : PrimeSpectrum A // I ≤ p.asIdeal ∧ p.asIdeal < J}

omit [IsNoetherianRing A] in
private theorem centerCut_belowVertex_chain {I J : Ideal A} {L : A}
    (hL : ∀ p : cutNonirrelevantMinimalPrimes I J, L ∉ p.val)
    (c : LTSeries (belowVertex (I ⊔ Ideal.span {L}) J)) :
    ∃ c' : LTSeries (belowVertex I J), c'.length = c.length + 1 := by
  let p := c.head.val
  let : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (J := p.asIdeal)
    (le_sup_left.trans c.head.property.1)
  have hqJ : q < J := hqp.trans_lt c.head.property.2
  let q' : belowVertex I J := ⟨⟨q, hq.1.1⟩, hq.1.2, hqJ⟩
  let f (z : belowVertex (I ⊔ Ideal.span {L}) J) : belowVertex I J :=
    ⟨z.val, le_sup_left.trans z.property.1, z.property.2⟩
  have hf : StrictMono f := fun _ _ h ↦ h
  have hL_in : L ∈ p.asIdeal := (le_sup_right.trans c.head.property.1)
    (Ideal.subset_span (Set.mem_singleton L))
  have hlt : q' < (c.map f hf).head := lt_of_le_of_ne hqp fun e ↦ by
    have he : q = p.asIdeal := congrArg (fun z ↦ z.val.asIdeal) e
    exact hL ⟨q, hq, hqJ.not_ge⟩ (he.symm ▸ hL_in)
  exact ⟨(c.map f hf).cons q' hlt, by simp⟩

omit [CharZero k] [IsNoetherianRing A] [Fintype σ] in
private theorem centerRadical_of_empty_belowVertex (x : σ → A)
    (I : Ideal A) (hI : I.IsHomogeneous G)
    (hvertex : ∀ p : HomogeneousIdeal G, p.toIdeal.IsPrime → p.toIdeal ≤ Ideal.span (Set.range x))
    (h : IsEmpty (belowVertex I (Ideal.span (Set.range x)))) :
    Ideal.span (Set.range x) ≤ I.radical := by
  rw [I.radical_eq_sInf, le_sInf_iff]
  rintro p ⟨hp, hPrime⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  by_contra hxj
  let q := p.homogeneousCore G
  have hq : q.toIdeal.IsPrime := hPrime.homogeneousCore
  have hIq : I ≤ q.toIdeal := by
    intro a ha
    apply q.isHomogeneous.mem_iff.mpr
    intro d
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨d,(decompose G a d).property⟩ (hp (hI.mem_iff.mp ha d))
  have hqJ := hvertex q hq
  have hqProper : q.toIdeal < Ideal.span (Set.range x) := lt_of_le_of_ne hqJ (fun e ↦
    hxj (Ideal.toIdeal_homogeneousCore_le G p (e.symm ▸ Ideal.subset_span (Set.mem_range_self j))))
  exact h.false ⟨⟨q.toIdeal,hq⟩,hIq,hqProper⟩

/-- Bounded center avoidance restricted to prime chains ending strictly below the
vertex. This variant needs at most the dimension of the affine cone many forms. -/
theorem exists_centerCut_sequence_belowVertex (x : σ → A) (hx : ∀ i, x i ∈ G 1)
    (I : Ideal A) (hI : I.IsHomogeneous G)
    (hvertex : ∀ p : HomogeneousIdeal G, p.toIdeal.IsPrime → p.toIdeal ≤ Ideal.span (Set.range x))
    (n : ℕ) (h : ∀ c : LTSeries (belowVertex I (Ideal.span (Set.range x))), c.length < n) :
    ∃ rows : List (σ → ℕ), rows.length = n ∧
      (∀ j : Fin rows.length, (∑ i, rows[j] i) ≤ Fintype.card
        (cutNonirrelevantMinimalPrimes
          (I ⊔ Ideal.span (centerLinearForm (k := k) x '' {c | c ∈ rows.take j}))
          (Ideal.span (Set.range x)))) ∧
      Ideal.span (Set.range x) ≤
        (I ⊔ Ideal.span (centerLinearForm (k := k) x '' {c | c ∈ rows})).radical := by
  classical
  induction n generalizing I with
  | zero =>
    have he : IsEmpty (belowVertex I (Ideal.span (Set.range x))) :=
      ⟨fun p ↦ (Nat.not_lt_zero _) (h (RelSeries.singleton _ p))⟩
    refine ⟨[], rfl, (fun j ↦ Fin.elim0 j), ?_⟩
    simpa using centerRadical_of_empty_belowVertex G x I hI hvertex he
  | succ n ih =>
    obtain ⟨c, hc, hAvoid⟩ := exists_centerLinearForm_avoiding (k := k) x I
    let L := centerLinearForm (k := k) x c
    let I' := I ⊔ Ideal.span {L}
    have hL : L ∈ G 1 := (G 1).sum_mem fun i _ ↦ (G 1).smul_mem _ (hx i)
    have hI' : I'.IsHomogeneous G := hI.sup (Ideal.homogeneous_span G _
      (by rintro _ rfl; exact ⟨1,hL⟩))
    have h' (q : LTSeries (belowVertex I' (Ideal.span (Set.range x)))) : q.length < n := by
      obtain ⟨q', hq'⟩ := centerCut_belowVertex_chain hAvoid q
      have hh := h q'
      omega
    obtain ⟨rows, hrows, hbound, hrad⟩ := ih I' hI' h'
    have hspan (t : List (σ → ℕ)) :
        I ⊔ Ideal.span (centerLinearForm (k := k) x '' {q | q ∈ c :: t}) =
          I' ⊔ Ideal.span (centerLinearForm (k := k) x '' {q | q ∈ t}) := by
      have he : {q | q ∈ c :: t} = {c} ∪ {q | q ∈ t} := by ext q; simp
      rw [he, Set.image_union, Set.image_singleton, Ideal.span_union, sup_assoc]
    refine ⟨c :: rows, by simp [hrows], ?_, by rwa [hspan]⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      change (∑ i, c i) ≤ Fintype.card (cutNonirrelevantMinimalPrimes
        (I ⊔ Ideal.span (centerLinearForm (k := k) x '' {q | q ∈ ([] : List (σ → ℕ))}))
        (Ideal.span (Set.range x)))
      simpa using hc
    | succ j =>
      change (∑ i, rows[j] i) ≤ Fintype.card (cutNonirrelevantMinimalPrimes
        (I ⊔ Ideal.span (centerLinearForm (k := k) x '' {q | q ∈ c :: rows.take j}))
        (Ideal.span (Set.range x)))
      rw [hspan]
      exact hbound j

/-- Linear Noether normalization of the expected dimension on a standard graded cone.
The integers in each row are bounded by the preceding minimum-prime count. -/
theorem exists_bounded_linear_normalization_on_cone (x : σ → A)
    (hx : ∀ i, x i ∈ G 1) [∀ n, Module.Finite k (G n)]
    (hzero : ∀ a ∈ G 0, ∃ c : k, algebraMap k A c = a)
    (hstd : ∀ n : ℕ, (G 1) ^ n = G n)
    (hxspan : G 1 ≤ (Ideal.span (Set.range x)).restrictScalars k)
    (hxprime : (Ideal.span (Set.range x)).IsPrime)
    (n : ℕ) (hdim : ringKrullDim A = n) :
    ∃ (rows : List (σ → ℕ)), rows.length = n ∧
      (∀ j : Fin rows.length, (∑ i, rows[j] i) ≤ Fintype.card
        (cutNonirrelevantMinimalPrimes
          (Ideal.span (centerLinearForm (k := k) x '' {c | c ∈ rows.take j}))
          (Ideal.span (Set.range x)))) ∧
      let g := MvPolynomial.aeval (R := k)
        (fun j : Fin rows.length ↦ centerLinearForm (k := k) x rows[j])
      g.toRingHom.Finite ∧ Function.Injective g ∧
        Ideal.span (Set.range x) ≤ (Ideal.span (Set.range
          (fun j : Fin rows.length ↦ centerLinearForm (k := k) x rows[j]))).radical := by
  classical
  let J := Ideal.span (Set.range x)
  have hvertex (p : HomogeneousIdeal G) (hp : p.toIdeal.IsPrime) : p.toIdeal ≤ J := by
    intro a ha
    rw [← sum_support_decompose G a]
    apply J.sum_mem
    intro d _
    by_cases h : d = 0
    · subst d
      obtain ⟨c, hc⟩ := hzero _ (decompose G a 0).property
      have hh := p.isHomogeneous.mem_iff.mp ha 0
      rw [← hc] at hh
      by_cases hc0 : c = 0
      · simp [← hc, hc0]
      · exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hh
          ((isUnit_iff_ne_zero.mpr hc0).map (algebraMap k A)))).elim
    · have hJd : G d ≤ J.restrictScalars k := by
        rw [← hstd]
        refine (pow_le_pow_left' hxspan d).trans ?_
        rw [← Submodule.restrictScalars_pow (A := k) h]
        exact Submodule.restrictScalars_mono k
          (by simpa using Ideal.pow_le_pow_right (I := J) (show 1 ≤ d by omega))
      exact hJd (decompose G a d).property
  have hchain (q : LTSeries (belowVertex (⊥ : Ideal A) J)) : q.length < n := by
    let J' : PrimeSpectrum A := ⟨J,hxprime⟩
    let u : LTSeries (PrimeSpectrum A) := q.map Subtype.val (fun _ _ h ↦ h)
    have ht : u.last < J' := q.last.property.2
    have hu := Order.LTSeries.length_le_krullDim (u.snoc J' ht)
    change ((u.snoc J' ht).length : WithBot ℕ∞) ≤ ringKrullDim A at hu
    rw [hdim] at hu
    have hu' : q.length + 1 ≤ n := by exact_mod_cast hu
    omega
  have hbot : (⊥ : Ideal A).IsHomogeneous G := by
    intro d a ha
    have hz : a = 0 := ha
    simp [hz]
  obtain ⟨rows, hrows, hcounts, hrad⟩ :=
    exists_centerCut_sequence_belowVertex G x hx ⊥ hbot hvertex n hchain
  simp only [bot_sup_eq] at hcounts hrad
  refine ⟨rows,hrows,hcounts,?_⟩
  let L : Fin rows.length → A := fun j ↦ centerLinearForm (k := k) x rows[j]
  have hL (j : Fin rows.length) : L j ∈ G 1 :=
    (G 1).sum_mem fun i _ ↦ (G 1).smul_mem _ (hx i)
  have he : Set.range L = centerLinearForm (k := k) x '' {c | c ∈ rows} := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨rows[j], List.get_mem rows j, rfl⟩
    · rintro ⟨c,hc,rfl⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hc
      exact ⟨j, congrArg (centerLinearForm (k := k) x) hj⟩
  have hf := finite_aeval_of_irrelevant_le_radical G L hL hstd J (IsNoetherian.noetherian _) hxspan
    (by rwa [he])
  let g := MvPolynomial.aeval (R := k) L
  have hs : ringKrullDim (MvPolynomial (Fin rows.length) k) = n := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp [hrows]
  have : FiniteRingKrullDim (MvPolynomial (Fin rows.length) k) :=
    FiniteRingKrullDim.of_ringKrullDim_eq_natCast hs
  exact ⟨hf, g.toRingHom.injective_of_isIntegral_of_ringKrullDim_le hf.to_isIntegral
    (by rw [hs,hdim]), by rwa [he]⟩

section PolynomialCone

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Bounded linear normalization for the coordinate ring of a polynomial cone. -/
theorem exists_bounded_linear_normalization_on_polynomial_cone
    (I : HomogeneousIdeal (homogeneousSubmodule σ k)) (hI : I.toIdeal ≠ ⊤)
    (n : ℕ) (hdim : ringKrullDim (MvPolynomial σ k ⧸ I.toIdeal) = n) :
    let x := fun i : σ ↦ Ideal.Quotient.mk I.toIdeal (X i)
    ∃ (rows : List (σ → ℕ)), rows.length = n ∧
      (∀ j : Fin rows.length, (∑ i, rows[j] i) ≤ Fintype.card
        (cutNonirrelevantMinimalPrimes
          (Ideal.span (centerLinearForm (k := k) x '' {c | c ∈ rows.take j}))
          (Ideal.span (Set.range x)))) ∧
      let g := MvPolynomial.aeval (R := k)
        (fun j : Fin rows.length ↦ centerLinearForm (k := k) x rows[j])
      g.toRingHom.Finite ∧ Function.Injective g ∧
        Ideal.span (Set.range x) ≤ (Ideal.span (Set.range
          (fun j : Fin rows.length ↦ centerLinearForm (k := k) x rows[j]))).radical := by
  classical
  intro x
  let G := I.quotientGrading
  let π := Ideal.Quotient.mkₐ k I.toIdeal
  have hx (i : σ) : x i ∈ G 1 :=
    Submodule.mem_map.mpr ⟨X i, isHomogeneous_X k i, rfl⟩
  let : ∀ d, Module.Finite k (G d) := fun d ↦ Module.Finite.iff_fg.mpr
    ((homogeneousSubmodule_fg σ k d).map π.toLinearMap)
  have hz : ∀ a ∈ G 0, ∃ c : k, algebraMap k (MvPolynomial σ k ⧸ I.toIdeal) c = a := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp ha
    rw [homogeneousSubmodule_zero] at hp
    obtain ⟨c,hc⟩ := Submodule.mem_one.mp hp
    exact ⟨c, by rw [← hc]; exact (π.commutes c).symm⟩
  have hs (d : ℕ) : (G 1) ^ d = G d := by
    change ((homogeneousSubmodule σ k 1).map π.toLinearMap) ^ d = (homogeneousSubmodule σ k d).map π.toLinearMap
    rw [← Submodule.map_pow, homogeneousSubmodule_one_pow]
  have hxs : G 1 ≤ (Ideal.span (Set.range x)).restrictScalars k := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp ha
    rw [homogeneousSubmodule_one_eq_span_X] at hp
    have hm : Submodule.span k (Set.range (X : σ → MvPolynomial σ k)) ≤
        (Ideal.comap π.toRingHom (Ideal.span (Set.range x))).restrictScalars k :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Ideal.subset_span (Set.mem_range_self i))
    exact hm hp
  have hv : I.toIdeal ≤ idealOfVars σ k := by
    rw [← ker_constantCoeff]
    intro p hp
    change constantCoeff p = 0
    have h0 := (mem_iff_homogeneousComponent_mem I.isHomogeneous p).mp hp 0
    rw [homogeneousComponent_zero] at h0
    by_contra hne
    exact hI (Ideal.eq_top_of_isUnit_mem _ h0
      ((isUnit_iff_ne_zero.mpr hne).map C))
  have hj : (Ideal.span (Set.range x)).IsPrime := by
    have he : Ideal.map π.toRingHom (idealOfVars σ k) = Ideal.span (Set.range x) := by
      change Ideal.map π.toRingHom (Ideal.span (Set.range X)) = _
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← he]
    exact Ideal.map_isPrime_of_surjective (f := π.toRingHom) Ideal.Quotient.mk_surjective
      (by rw [show RingHom.ker π.toRingHom = I.toIdeal from Ideal.mk_ker]; exact hv)
  exact exists_bounded_linear_normalization_on_cone G x hx hz hs hxs hj n hdim

end PolynomialCone

end GonalityDensity

#print axioms GonalityDensity.exists_centerCut_sequence_belowVertex

#print axioms GonalityDensity.exists_bounded_linear_normalization_on_cone

#print axioms GonalityDensity.exists_bounded_linear_normalization_on_polynomial_cone
