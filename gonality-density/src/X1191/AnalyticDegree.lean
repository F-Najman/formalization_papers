import X1191.CuspCount
import X1191.SiegelOrders

/-! Sum of positive logarithmic cusp orders on the actual Γ¹(191) cusp orbits. -/

open Matrix Filter Complex TauCeti
open _root_.UpperHalfPlane hiding I
open scoped MatrixGroups Topology Real

namespace X1191.AnalyticDegree
open CuspOrders
noncomputable section

abbrev Orbit := (CuspCount.group.map sl2zToPSL2R).CuspOrbit

local instance : CuspCount.group.FiniteIndex := by
  unfold CuspCount.group CuspWidths.gammaUpperOne
  infer_instance

private instance : Finite Orbit := Nat.finite_of_card_ne_zero (CuspCount.cusp_count ▸ by decide)

private def cyclicIndex (i : Idx) : Fin 95 :=
  ⟨label i - 1, by
    have h : ∀ j : Idx, label j ≤ 95 := by decide +kernel
    have := h i
    omega⟩

private theorem cyclicIndex_spec (i : Idx) : (cyclicIndex i).val + 1 = label i := by
  have hp : ∀ k : Idx, 0 < label k := by decide +kernel
  have := hp i
  change label i - 1 + 1 = label i
  omega

private def cyclicEquiv : Idx ≃ Fin 95 := Equiv.ofBijective cyclicIndex <|
  Finite.surjective_iff_bijective.mp fun j ↦ by
    obtain ⟨i,hi⟩ := labels_cover j
    exact ⟨i, Fin.ext (by have := cyclicIndex_spec i; omega)⟩

def cusp (i : Idx) : Orbit := CuspCount.labelled (cyclicEquiv i)

private theorem cusp_injective : Function.Injective cusp :=
  CuspCount.labelled_injective.comp cyclicEquiv.injective

/-- The wide cusp indexing enumerates the same cusps as the residue labels. -/
theorem range_eq : Set.range cusp = Set.range CuspCount.labelled := by
  ext x
  exact ⟨fun ⟨i,hi⟩ ↦ ⟨_,hi⟩, fun ⟨j,hj⟩ ↦ ⟨cyclicEquiv.symm j, by simpa [cusp] using hj⟩⟩

/-- The candidate divisor coefficient at any cusp orbit. -/
def valuation (e : Vector) (s : ℤ) (P : Orbit) : ℤ := by
  classical
  exact if h : P ∈ Set.range cusp then orderAt e h.choose else s

theorem valuation_cusp (e : Vector) (s : ℤ) (i : Idx) :
    valuation e s (cusp i) = orderAt e i := by
  classical
  have hm : cusp i ∈ Set.range cusp := ⟨i,rfl⟩
  rw [valuation, dite_eq_left hm, cusp_injective hm.choose_spec]

theorem valuation_other (e : Vector) (s : ℤ) {P : Orbit} (h : P ∉ Set.range cusp) :
    valuation e s P = s := by classical exact dite_eq_right h

/-- Sum of the positive orders on the full set of 190 cusp orbits. -/
def positiveOrderSum (v : Orbit → ℤ) : ℤ :=
  letI := Fintype.ofFinite Orbit
  ∑ P, max (v P) 0

set_option maxRecDepth 4096 in
theorem positiveOrderSum_eq (e : Vector) (s : ℤ) :
    positiveOrderSum (valuation e s) = CuspOrders.degree e s := by
  classical
  letI := Fintype.ofFinite Orbit
  let S : Set Orbit := Set.range cusp
  letI : Fintype ↥S := Subtype.fintype (fun x : Orbit ↦ x ∈ S)
  letI : Fintype ↥(Sᶜ) := Subtype.fintype (fun x : Orbit ↦ x ∉ S)
  let f : Orbit → ℤ := fun x ↦ max (valuation e s x) 0
  have hfirst : (∑ x : S, f x.val) = ∑ i, max (orderAt e i) 0 := by
    rw [← Equiv.sum_comp (Equiv.ofInjective cusp cusp_injective) (fun x : S ↦ f x.val)]
    simp [f, valuation_cusp]
  have hrest (x : ↥(Sᶜ)) : f x.val = max s 0 := by
    rw [show f x.val = max (valuation e s x.val) 0 from rfl, valuation_other _ _ x.property]
  have hcard : Fintype.card ↥(Sᶜ) = 95 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    simpa [S,range_eq] using CuspCount.remaining_count
  calc
    _ = (∑ x : S, f x.val) + ∑ x : ↥(Sᶜ), f x.val :=
      (Fintype.sum_subtype_add_sum_subtype (ι := Orbit) (fun x : Orbit ↦ x ∈ S) f).symm
    _ = _ := by simp only [hfirst,hrest,Finset.sum_const,Finset.card_univ,hcard]; rfl

/-- Logarithmic order at a cusp, computed in the local parameter of its signed
stabilizer. -/
def HasOrders (f : ℍ → ℂ) (v : Orbit → ℤ) : Prop := ∀ σ : SL(2,ℤ),
  let w : ℕ := if (σ 0 0 : ZMod 191) = 0 then 1 else 191
  Tendsto (fun τ : ℍ ↦ Real.log ‖f (σ • τ)‖ / (SiegelOrders.qLog τ / w)) atImInfty
    (𝓝 (v (CuspCount.group.cuspOrbitOfSL2Z σ) : ℝ))

/-- The entire cusp-order function of an admissible Siegel product. -/
theorem product_hasOrders {e : Vector} {s : ℤ} (ha : Admissible e s) :
    HasOrders (SiegelOrders.product e) (valuation e s) := by
  intro σ
  by_cases hz : (σ 0 0 : ZMod 191) = 0
  · have hnot : CuspCount.group.cuspOrbitOfSL2Z σ ∉ Set.range cusp := by
      rw [range_eq, CuspCount.orbit_mem_range_labelled_iff]
      exact not_not_intro hz
    have hdiv : (191 : ℤ) ∣ σ 0 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    simpa only [hz, ite_true, Nat.cast_one, div_one, valuation_other e s hnot] using
      SiegelOrders.narrow_cusp_order e s ha σ hdiv
  · have hm : CuspCount.group.cuspOrbitOfSL2Z σ ∈ Set.range cusp := by
      rwa [range_eq, CuspCount.orbit_mem_range_labelled_iff]
    obtain ⟨i,hi⟩ := hm
    have h := (CuspCount.labelled_eq_orbit_iff (cyclicEquiv i) σ).mp hi
    change (σ 0 0 : ZMod 191) = (((cyclicIndex i).val + 1 : ℕ) : ZMod 191) ∨
      (σ 0 0 : ZMod 191) = -(((cyclicIndex i).val + 1 : ℕ) : ZMod 191) at h
    rw [cyclicIndex_spec] at h
    have hmod : (σ 0 0) ≡ (label i : ℤ) [ZMOD 191] ∨
        (σ 0 0) ≡ -(label i : ℤ) [ZMOD 191] := by
      rcases h with h | h
      · left
        apply (ZMod.intCast_eq_intCast_iff _ _ 191).mp
        simpa only [Int.cast_natCast] using h
      · right
        apply (ZMod.intCast_eq_intCast_iff _ _ 191).mp
        simpa only [Int.cast_neg, Int.cast_natCast] using h
    simpa only [hz, ite_false, Nat.cast_ofNat, ← hi, valuation_cusp] using
      SiegelOrders.wide_cusp_order e s ha σ i hmod

/-- 478 is the positive logarithmic cusp-order sum of the actual analytic
Siegel product corresponding to H₄H₇/(H₁H₈). -/
theorem witness_cusp_degree : ∃ v, HasOrders (SiegelOrders.product witness) v ∧
    positiveOrderSum v = 478 :=
  ⟨valuation witness 0, product_hasOrders witness_admissible,
    (positiveOrderSum_eq witness 0).trans witness_degree⟩

#print axioms witness_cusp_degree
#print axioms positiveOrderSum_eq
end
end X1191.AnalyticDegree
