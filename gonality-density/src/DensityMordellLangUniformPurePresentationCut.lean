import DensityMordellLangPurePresentationCount
import DensityMordellLangPureCutComponentSeparator
import DensityMordellLangPureComponentCutHeight

/-! # A bounded proper step from the original homogeneous presentation -/

namespace GonalityDensity

open MvPolynomial Finset

/-- Starting with the equations defining a pure intersection, extend a prescribed
proper cut of a chosen component to a proper cut on every component. Both bounds
are uniform in the equations, the component and the point. The selected new
components (including those at the boundary of a projection chart) are preserved. -/
theorem exists_uniform_pure_presentation_cut {k σ ι : Type*}
    [Field k] [NumberField k] [Fintype σ] [Nonempty σ] [Fintype ι]
    {s r : ℕ} (j : Fin r) (hs : s+r = Fintype.card σ) (D L : ℕ) :
    ∃ V : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ F : ι → MvPolynomial σ k, (∀ i, ∃ d ≤ D, (F i).IsHomogeneous d) →
      let I := Ideal.span (Set.range F)
      (∀ q ∈ I.minimalPrimes, q.height = s) → ∀ p ∈ I.minimalPrimes,
      ∀ (Q : MvPolynomial σ k) (d : ℕ), 0 < d → d ≤ L → Q.IsHomogeneous d → Q ∉ p →
      ∃ g ≤ V, 0 < g ∧ ∃ G : MvPolynomial σ k, G.IsHomogeneous g ∧
        G.logHeight ≤ K*(1 + Q.logHeight + ∑ i, (F i).logHeight) ∧
        (∀ q ∈ I.minimalPrimes, G ∉ q) ∧
        (∀ m : Ideal (MvPolynomial σ k), ∀ [m.IsPrime], p ≤ m → (G ∈ m ↔ Q ∈ m)) ∧
        (∀ a ∈ (I ⊔ Ideal.span {G}).minimalPrimes, a.height = s+1) ∧
        (p ⊔ Ideal.span {G}).minimalPrimes = (p ⊔ Ideal.span {Q}).minimalPrimes := by
  classical
  let n := Fintype.card σ
  let t := s*(s*D-1)
  let N := n^(s+(n-s))*((s+t).choose t)^s
  obtain ⟨E,hE,C,hC,hsep⟩ := exists_uniform_pure_cut_component_separator
    (k:=k) (σ:=σ) (ι:=ι) j hs D N
  let U := Fin L × Fin E × Fin (N+1)
  have hc (z : U) := exists_bounded_component_preserving_cut (k:=k) (σ:=σ)
    (ι:=Fin z.2.2.val) (z.1.val+1) (z.2.1.val+1) (Nat.succ_pos _) (Nat.succ_pos _)
  choose c hn hpen using hc
  obtain ⟨A,hA⟩ := Finite.bddAbove_range c
  let K := max 1 (max 0 A * (1+C))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨max L (L*E), K, zero_le_one.trans hK,?_⟩
  intro F hF I hh p hp Q d hd hdL hQ hQp
  let : p.IsPrime := hp.isPrime
  have hsum : 0 ≤ ∑ i, (F i).logHeight := Finset.sum_nonneg fun i _ ↦ MvPolynomial.logHeight_nonneg _
  have hq0 := MvPolynomial.logHeight_nonneg Q
  have hcount : I.minimalPrimes.ncard ≤ N := ncard_minimalPrimes_of_pure_cut_le F s D
    (fun i ↦ by obtain ⟨e,he,h⟩ := hF i; exact h.totalDegree_le.trans he) hh
  have hfinish (G : MvPolynomial σ k) (hG : ∀ q ∈ I.minimalPrimes, G ∉ q)
      (hm : ∀ m : Ideal (MvPolynomial σ k), ∀ [m.IsPrime], p ≤ m → (G ∈ m ↔ Q ∈ m)) :
      (∀ a ∈ (I ⊔ Ideal.span {G}).minimalPrimes, a.height = s+1) ∧
      (p ⊔ Ideal.span {G}).minimalPrimes = (p ⊔ Ideal.span {Q}).minimalPrimes :=
    ⟨height_minimalPrime_of_pure_cut I hh G hG,selected_cut_minimalPrimes_eq p G Q hm⟩
  rcases hsep F hF hh hcount p hp with h | ⟨e,he,he₀,T,hT,hT₀,hTp,havoid,hTH⟩
  · have hG : ∀ q ∈ I.minimalPrimes, Q ∉ q := by
      intro q hq
      have heq : q = p := Set.mem_singleton_iff.mp (h ▸ hq)
      exact heq ▸ hQp
    have hm (m : Ideal (MvPolynomial σ k)) [m.IsPrime] (_ : p ≤ m) : Q ∈ m ↔ Q ∈ m := Iff.rfl
    refine ⟨d,hdL.trans (le_max_left _ _),hd,Q,hQ,?_,hG,hm,hfinish Q hG hm⟩
    exact (by linarith : Q.logHeight ≤ 1 + Q.logHeight + ∑ i, (F i).logHeight).trans
      (le_mul_of_one_le_left (by positivity) hK)
  · let S : Set (Ideal (MvPolynomial σ k)) := {q | q ∈ I.minimalPrimes ∧ q ≠ p}
    have hS : S ⊆ I.minimalPrimes := fun _ h ↦ h.1
    let := (I.finite_minimalPrimes_of_isNoetherianRing.subset hS).fintype
    let f := Fintype.equivFin S
    let J (i : Fin (Fintype.card S)) := (f.symm i).val
    let (i : Fin (Fintype.card S)) : (J i).IsPrime := (f.symm i).property.1.isPrime
    have hN : Fintype.card S ≤ N := by
      have heq : S.ncard = Fintype.card S := by simp [Set.ncard]
      rw [← heq]
      exact (Set.ncard_le_ncard hS I.finite_minimalPrimes_of_isNoetherianRing).trans hcount
    let z : U := (⟨d-1,by omega⟩,⟨e-1,by omega⟩,⟨Fintype.card S,by omega⟩)
    have hdz : z.1.val+1=d := Nat.sub_add_cancel hd
    have hez : z.2.1.val+1=e := Nat.sub_add_cancel he₀
    have hspec := hpen z
    rw [hdz,hez] at hspec
    obtain ⟨G,hG,hGH,hGp,hGJ,hm⟩ := hspec Q T hQ hT hT₀ p hQp hTp J
      (fun i ↦ havoid _ (f.symm i).property.1 (f.symm i).property.2)
    have hGa (q) (hq : q ∈ I.minimalPrimes) : G ∉ q := by
      by_cases h : q=p
      · exact h ▸ hGp
      · simpa only [J,Equiv.symm_apply_apply] using hGJ (f ⟨q,hq,h⟩)
    refine ⟨d*e,(Nat.mul_le_mul hdL he).trans (le_max_right _ _),Nat.mul_pos hd he₀,G,hG,?_,
      hGa,hm,hfinish G hGa hm⟩
    have hcA : c z ≤ max 0 A := (hA (Set.mem_range_self z)).trans (le_max_right _ _)
    have hT' : 1 + Q.logHeight + T.logHeight ≤ (1+C)*(1+Q.logHeight+∑ i, (F i).logHeight) := by
      nlinarith [mul_nonneg hC hq0]
    refine hGH.trans ((mul_le_mul hcA hT' (by linarith [MvPolynomial.logHeight_nonneg T]) (le_max_left _ _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_pure_presentation_cut
