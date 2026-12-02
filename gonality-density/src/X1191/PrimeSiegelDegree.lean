import X1191.PrimeSiegelOrders
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor

/-! Degree and total order of the prime-level Siegel products. -/

open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open _root_.UpperHalfPlane
open scoped Manifold

namespace X1191.PrimeSiegelDegree
open PrimeProduct PrimeSiegelOrders
noncomputable section

variable {p : ℕ} [Fact p.Prime]

private instance : (PrimeCusps.group p).FiniteIndex := by
  unfold PrimeCusps.group CuspWidths.gammaUpperOne
  infer_instance

private instance : CompactSpace (Surface p) :=
  (PrimeCusps.group p).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

private abbrev orbitFintype (hp : 5 ≤ p) : Fintype (Orbit p) := by
  have : Finite (Orbit p) :=
    Nat.finite_of_card_ne_zero (PrimeCusps.cusp_count (by omega : p ≠ 2) ▸ by omega)
  exact Fintype.ofFinite _

omit [Fact p.Prime] in
private theorem G_ne_zero (hp : 5 ≤ p) (e : Idx p → ℤ) (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ)) :
    G ≠ 0 := by
  intro hz
  have h := hG UpperHalfPlane.I
  rw [hz, MeromorphicFunction.coe_zero] at h
  exact product_ne_zero hp e UpperHalfPlane.I (OnePoint.coe_injective h.symm)

omit [Fact p.Prime] in
private theorem order_coe_cuspOrder (G : MeromorphicFunction (Surface p)) (hG : G ≠ 0)
    (P : Orbit p) : MeromorphicFunction.order (ofCusp P) G = cuspOrder G P := by
  have h := (MeromorphicFunction.order (ofCusp P)).ne_top_iff.mpr hG
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
  rw [cuspOrder_eq_of_order_eq hn.symm, hn]

omit [Fact p.Prime] in
private theorem order_interior (hp : 5 ≤ p) (e : Idx p → ℤ)
    (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ))
    (τ : ℍ) : MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ)) G = 0 := by
  rw [MeromorphicFunction.order_eq_zero_iff, hG]
  exact ⟨fun h ↦ product_ne_zero hp e τ (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩

private theorem sum_split (hp : 5 ≤ p) {A : Type*} [AddCommMonoid A]
    (f : Orbit p → A) (a : A)
    (ha : ∀ P, P ∉ Set.range (PrimeCusps.labelled (p := p)) → f P = a) :
    let := orbitFintype hp
    (∑ P, f P) = (∑ i : Idx p, f (PrimeCusps.labelled i)) + ((p-1)/2) • a := by
  classical
  let := orbitFintype hp
  let S : Set (Orbit p) := Set.range (PrimeCusps.labelled (p := p))
  let : Fintype ↥S := Subtype.fintype (fun P : Orbit p ↦ P ∈ S)
  let : Fintype ↥(Sᶜ) := Subtype.fintype (fun P : Orbit p ↦ P ∉ S)
  have hfirst : (∑ P : S, f P.val) = ∑ i : Idx p, f (PrimeCusps.labelled i) := by
    rw [← Equiv.sum_comp
      (Equiv.ofInjective (PrimeCusps.labelled (p := p)) (PrimeCusps.labelled_injective (p := p)))
      (fun P : S ↦ f P.val)]
    rfl
  have hrest (P : ↥(Sᶜ)) : f P.val = a := ha P.val P.property
  have hcard : Fintype.card ↥(Sᶜ) = (p-1)/2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact PrimeCusps.remaining_count (by omega)
  calc
    _ = (∑ P : S, f P.val) + ∑ P : ↥(Sᶜ), f P.val :=
      (Fintype.sum_subtype_add_sum_subtype (ι := Orbit p) (fun P ↦ P ∈ S) f).symm
    _ = _ := by simp only [hfirst, hrest, Finset.sum_const, Finset.card_univ, hcard]

def degreeValue (p : ℕ) (e : Idx p → ℤ) (s : ℤ) : ℝ :=
  (∑ i, max (wideValue p e i) 0) + ((p-1)/2 : ℕ) • max (s : ℝ) 0

/-- The degree of a nonconstant admissible Siegel product is the sum of the positive
wide cusp orders plus the positive narrow order times the number of narrow cusps. -/
theorem map_degree (hp : 5 ≤ p) (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s)
    (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ))
    (hne : ∃ x y, G x ≠ G y) :
    (RiemannSurface.degree G : ℝ) = degreeValue p e s := by
  classical
  let := orbitFintype hp
  let φ : FiniteHolomorphicMap (Surface p) (OnePoint ℂ) := .ofMDifferentiable G.mdifferentiable hne
  let S : Finset (Orbit p) := Finset.univ.filter (fun P ↦ 0 < cuspOrder G P)
  let j : Orbit p ↪ Surface p := ⟨ofCusp, fun _ _ h ↦ ofCusp.inj h⟩
  have hzero (P : Orbit p) : G (ofCusp P) = ((0 : ℂ) : OnePoint ℂ) ↔
      0 < cuspOrder G P := by
    rw [← MeromorphicFunction.order_pos_iff, order_coe_cuspOrder G (G_ne_zero hp e G hG)]
    exact WithTop.coe_lt_coe
  have hz : (φ.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset = S.map j := by
    ext x
    cases x with
    | ofQuotient q =>
      induction q using Quotient.inductionOn with | _ τ =>
        simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_map]
        change (G (ofQuotient (Quotient.mk _ τ)) = _) ↔ _
        rw [hG]
        simp [j, product_ne_zero hp e]
    | ofCusp P =>
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
      change (G (ofCusp P) = _) ↔ j P ∈ S.map j
      rw [Finset.mem_map', hzero]
      simp [S]
  have hm (P : Orbit p) (hP : P ∈ S) :
      (localMultiplicity φ (ofCusp P) : ℝ) = (cuspOrder G P : ℝ) := by
    have h := MeromorphicFunction.order_sub_algebraMap_eq_localMultiplicity hne
      ((hzero P).mpr (Finset.mem_filter.mp hP).2)
    rw [map_zero, sub_zero, order_coe_cuspOrder G (G_ne_zero hp e G hG)] at h
    exact_mod_cast h.symm
  calc
    _ = (RiemannSurface.degree φ : ℝ) := rfl
    _ = ∑ P ∈ S, (localMultiplicity φ (ofCusp P) : ℝ) := by
      rw [degree_eq_fiber_sum φ ((0 : ℂ) : OnePoint ℂ), hz, Finset.sum_map, Nat.cast_sum]
      rfl
    _ = ∑ P ∈ S, (cuspOrder G P : ℝ) := Finset.sum_congr rfl hm
    _ = ∑ P, max (cuspOrder G P : ℝ) 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      by_cases h : 0 < cuspOrder G P
      · rw [ite_eq_left h, max_eq_left (by exact_mod_cast h.le)]
      · rw [ite_eq_right h, max_eq_right (by exact_mod_cast le_of_not_gt h)]
    _ = _ := by
      rw [sum_split hp _ (max (s : ℝ) 0) (fun P hP ↦ by
        rw [cuspOrder_eq_of_order_eq (order_narrow hp e s ha G hG P hP)])]
      simp [degreeValue, order_wide hp e G hG]

/-- The degree formula also holds for constant products, for which both sides vanish. -/
theorem map_degree_all (hp : 5 ≤ p) (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s)
    (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ)) :
    (RiemannSurface.degree G : ℝ) = degreeValue p e s := by
  classical
  by_cases hne : ∃ x y, G x ≠ G y
  · exact map_degree hp e s ha G hG hne
  push Not at hne
  let z := product p e UpperHalfPlane.I
  have hz : z ≠ 0 := product_ne_zero hp e _
  have he (x : Surface p) : G x = (z : OnePoint ℂ) :=
    (hne x (ofQuotient (Quotient.mk _ UpperHalfPlane.I))).trans (hG _)
  have hd : RiemannSurface.degree G = 0 := by
    rw [funext he]
    simp [RiemannSurface.degree, fiberMultiplicitySum, localMultiplicity_const]
  have ho (P : Orbit p) : cuspOrder G P = 0 :=
    cuspOrder_eq_of_order_eq (MeromorphicFunction.order_eq_zero_iff.mpr (by
      rw [he]
      exact ⟨fun h ↦ hz (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩))
  let := orbitFintype hp
  have hsum : (∑ P : Orbit p, max (cuspOrder G P : ℝ) 0) = 0 := by simp [ho]
  rw [sum_split hp _ (max (s : ℝ) 0) (fun P hP ↦ by
    rw [cuspOrder_eq_of_order_eq (order_narrow hp e s ha G hG P hP)])] at hsum
  rw [hd, Nat.cast_zero]
  simpa only [order_wide hp e G hG, degreeValue] using hsum.symm

/-- The signed sum of the wide and narrow orders is zero. -/
theorem sum_orders (hp : 5 ≤ p) (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s)
    (G : MeromorphicFunction (Surface p))
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ)) :
    (∑ i, wideValue p e i) + ((p-1)/2 : ℕ) • (s : ℝ) = 0 := by
  classical
  let := orbitFintype hp
  let D := (MeromorphicFunction.orderSystem (Surface p)).principalDivisor
    (Additive.ofMul (Units.mk0 G (G_ne_zero hp e G hG)))
  let j : Orbit p ↪ Surface p := ⟨ofCusp, fun _ _ h ↦ ofCusp.inj h⟩
  have hD : WeilDivisor.degree D = 0 := MeromorphicFunction.degree_principalDivisor _
  have hcoeff (x : Surface p) :
      MeromorphicFunction.order x G = (D x : WithTop ℤ) :=
    MeromorphicFunction.order_eq_principalDivisor_mk0 (G_ne_zero hp e G hG) x
  have hsubset : D.support ⊆ (Finset.univ : Finset (Orbit p)).map j := by
    intro x hx
    cases x with
    | ofQuotient q =>
      induction q using Quotient.inductionOn with | _ τ =>
        have h := hcoeff (ofQuotient (Quotient.mk _ τ))
        rw [order_interior hp e G hG] at h
        exact False.elim (Finsupp.mem_support_iff.mp hx (by exact_mod_cast h.symm))
    | ofCusp P =>
      exact Finset.mem_map.mpr ⟨P, Finset.mem_univ _, rfl⟩
  have hsign : (∑ P : Orbit p, cuspOrder G P) = 0 := by
    rw [WeilDivisor.degree_apply, Finset.sum_subset hsubset
      (fun x _ hxs ↦ Finsupp.notMem_support_iff.mp hxs), Finset.sum_map] at hD
    change (∑ P : Orbit p, D (ofCusp P)) = 0 at hD
    have he (P : Orbit p) : cuspOrder G P = D (ofCusp P) :=
      cuspOrder_eq_of_order_eq (hcoeff (ofCusp P))
    simpa only [he] using hD
  have hsign' : (∑ P : Orbit p, (cuspOrder G P : ℝ)) = 0 := by exact_mod_cast hsign
  rw [sum_split hp _ (s : ℝ) (fun P hP ↦ by
    rw [cuspOrder_eq_of_order_eq (order_narrow hp e s ha G hG P hP)])] at hsign'
  simpa [order_wide hp e G hG] using hsign'

/-- The Bernoulli order sum vanishes for every admissible vector. -/
theorem sum_orders_of_admissible (hp : 5 ≤ p) (e : Idx p → ℤ) (s : ℤ)
    (ha : Admissible p e s) :
    (∑ i, wideValue p e i) + ((p-1)/2 : ℕ) • (s : ℝ) = 0 := by
  obtain ⟨G, hG⟩ := PrimeProduct.exists_meromorphic (by omega : p ≠ 2) e s ha
  exact sum_orders hp e s ha G hG

#print axioms map_degree_all
#print axioms sum_orders_of_admissible

end
end X1191.PrimeSiegelDegree
