import DensityMordellLangPureComponentCut
import DensityMordellLangDegreeParameterCuts

/-! # A uniform component bound for overdetermined pure cutting presentations -/

namespace GonalityDensity

open MvPolynomial Finset

variable {k τ ι : Type*} [Field k] [CharZero k] [Fintype τ] [Fintype ι]

/-- Simultaneous parameter selection for all components of the prescribed
height. If the original ideal has no component below height s, one set of s
bounded-degree linear combinations contains all its height-s components
as components of a pure codimension-s system. -/
theorem exists_equicodimensional_subsystem (f : ι → MvPolynomial τ k) (s D : ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ D)
    (hh : ∀ p ∈ (Ideal.span (Set.range f)).minimalPrimes, (s:ℕ∞) ≤ p.height) :
    ∃ g : Fin s → MvPolynomial τ k,
      (∀ j, (g j).totalDegree ≤ D) ∧ Ideal.span (Set.range g) ≤ Ideal.span (Set.range f) ∧
      (∀ p ∈ (Ideal.span (Set.range g)).minimalPrimes, p.height = s) ∧
      ∀ p ∈ (Ideal.span (Set.range f)).minimalPrimes, p.height = s →
        p ∈ (Ideal.span (Set.range g)).minimalPrimes := by
  classical
  let I := Ideal.span (Set.range f)
  have hc : ∀ n ≤ s, ∃ g : Fin n → MvPolynomial τ k,
      (∀ j, (g j).totalDegree ≤ D) ∧ Ideal.span (Set.range g) ≤ I ∧
      ∀ p ∈ (Ideal.span (Set.range g)).minimalPrimes, p.height = n := by
    intro n
    induction n with
    | zero =>
      intro _
      let g : Fin 0 → MvPolynomial τ k := Fin.elim0
      have hg : Ideal.span (Set.range g) = ⊥ := by simp
      refine ⟨g,fun i ↦ i.elim0,hg ▸ bot_le,?_⟩
      intro p hp
      let : p.IsPrime := hp.isPrime
      rw [hg] at hp
      simpa using Ideal.height_eq_zero_iff.mpr hp
    | succ n ih =>
      intro hns
      obtain ⟨g,hg,hI,hgt⟩ := ih (by omega)
      let J := Ideal.span (Set.range g)
      let U := J.minimalPrimes
      let : Fintype U := J.finite_minimalPrimes_of_isNoetherianRing.fintype
      have havoid (q : U) : ∃ t, f t ∉ q.val := by
        by_contra! h
        have hle : I ≤ q.val := Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact h j)
        let : q.val.IsPrime := q.property.isPrime
        obtain ⟨p,hp,hpq⟩ := Ideal.exists_minimalPrimes_le hle
        have H := (hh p hp).trans (Ideal.height_mono hpq)
        rw [hgt q.val q.property] at H
        exact (by omega : ¬ s ≤ n) (by exact_mod_cast H)
      obtain ⟨c,_,hx,hC⟩ := exists_small_cutting_equation_avoiding_ideals (k := k) I f
        (fun j ↦ Ideal.subset_span (Set.mem_range_self j)) (fun q : U ↦ q.val) havoid
      let x := ∑ i, (c i : k) • f i
      let g' := Matrix.vecCons x g
      have hJ : Ideal.span (Set.range g') = J ⊔ Ideal.span {x} := by
        simp only [g',Matrix.range_cons,Ideal.span_union,J,sup_comm]
      have hxd : x.totalDegree ≤ D := totalDegree_finsetSum_le fun i _ ↦ (totalDegree_smul_le _ _).trans (hd i)
      refine ⟨g',Fin.cases hxd (fun i ↦ hg i),hJ ▸ sup_le hI (Ideal.span_le.mpr (by simpa using hx)),?_⟩
      intro p hp
      have h := height_minimalPrime_of_pure_cut J hgt x (fun q hq ↦ hC ⟨q,hq⟩) p (hJ ▸ hp)
      simpa using h
  obtain ⟨g,hg,hI,hgt⟩ := hc s le_rfl
  refine ⟨g,hg,hI,hgt,?_⟩
  intro p hp hh'
  let : p.IsPrime := hp.isPrime
  obtain ⟨q,hq,hqp⟩ := Ideal.exists_minimalPrimes_le (hI.trans hp.le)
  let : q.IsPrime := hq.isPrime
  have he := q.eq_of_le_of_height_le hqp (by rw [hh',hgt q hq])
  exact he ▸ hq

/-- Count components of a pure ideal in the original cutting equations,
without requiring the number of supplied equations to equal the codimension. -/
theorem ncard_minimalPrimes_of_pure_cut_le (f : ι → MvPolynomial τ k) (s D : ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ D)
    (hh : ∀ p ∈ (Ideal.span (Set.range f)).minimalPrimes, p.height = s) :
    let n := Fintype.card τ
    let N := s*(s*D-1)
    (Ideal.span (Set.range f)).minimalPrimes.ncard ≤ n^(s+(n-s))*((s+N).choose N)^s := by
  obtain ⟨g,hg,_,_,hm⟩ := exists_equicodimensional_subsystem f s D hd (fun p hp ↦ (hh p hp).ge)
  let T : Set (Ideal (MvPolynomial τ k)) := {p | p ∈ (Ideal.span (Set.range g)).minimalPrimes ∧ p.height = s}
  have hT : T.Finite := (Ideal.span (Set.range g)).finite_minimalPrimes_of_isNoetherianRing.subset
    fun _ h ↦ h.1
  have hi : (Ideal.span (Set.range f)).minimalPrimes ⊆ T := fun p hp ↦ ⟨hm p hp (hh p hp),hh p hp⟩
  exact (Set.ncard_le_ncard hi hT).trans (ncard_expectedHeight_minimalPrimes_le g D hg)

end GonalityDensity

#print axioms GonalityDensity.ncard_minimalPrimes_of_pure_cut_le
