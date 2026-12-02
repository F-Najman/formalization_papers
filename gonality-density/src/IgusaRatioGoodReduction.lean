import IgusaTameGenusGenericRatio
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction

/-! # Integrality of the marked coordinate ratio away from the poles of j -/

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open IsLocalRing IsDedekindDomain IsDiscreteValuationRing
namespace IgusaTameGenus
noncomputable section
attribute [local instance] Classical.decEq

variable {F : Type*} [Field F]

private theorem coordinate_eq (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    P ≠ 0 → affineX P = P.xCoord := by
  intro h
  cases P with
  | zero => exact (h rfl).elim
  | some => rfl

section Reduction
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (u : HeightOneSpectrum R)
local notation "v" => u.valuation F
variable (W : WeierstrassCurve F) [W.IsElliptic] [IsIntegral (u.valuation F).valuationSubring W]
    [(integralModel (u.valuation F).valuationSubring W).IsElliptic]

omit [W.IsElliptic] in
private theorem residue_affineX (P : W.toAffine.Point) (hP : P ≠ 0) (hx : v (affineX P) ≤ 1) :
    affineX (reductionHom v P) = residue _ (⟨affineX P,hx⟩ : (u.valuation F).valuationSubring) := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    have h' := (some_mem_nonsingularReduction_iff v h hx).mp
      (show Point.some x y h ∈ W.toAffine.nonsingularReduction v by simp)
    rw [reductionHom_some_of_valuation_le_one v h hx h']
    rfl

/-- On a good model with prime-to-residue-characteristic torsion, the difference
of the abscissae of P and 2P is a unit whenever 2P and 3P are nonzero. -/
theorem valuation_markedXRatio_le_one {n : ℕ} (hn : (n : R) ∉ u.asIdeal)
    (P Q : W.toAffine.Point) (hp : n • P = 0) (hq : n • Q = 0) (hq₀ : Q ≠ 0)
    (h₂ : P + P ≠ 0) (h₃ : P + P + P ≠ 0) : v (markedXRatio P Q) ≤ 1 := by
  have hp₀ : P ≠ 0 := by intro h; exact h₂ (by simp [h])
  let r := reductionHom v (W := W.toAffine)
  have red_inj := injOn_reductionHom_torsionBy (F := F) (W := W.toAffine) u hn
  have hpn : P ∈ AddSubgroup.torsionBy W.toAffine.Point n := AddSubgroup.torsionBy.nsmul_iff.mpr hp
  have hp₂ : n • (P + P) = 0 := by simp [hp]
  have red_ne (S : W.toAffine.Point) (hS : S ≠ 0) (hnS : n • S = 0) : r S ≠ 0 := by
    intro hz
    exact hS (eq_zero_of_reductionHom_eq_zero_of_nsmul_eq_zero u hn hz hnS)
  have hu (S : W.toAffine.Point) (hS : S ≠ 0) (hnS : n • S = 0) : v (affineX S) ≤ 1 := by
    rw [coordinate_eq W S hS]
    exact (valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero u hn hS hnS).1
  let a : (u.valuation F).valuationSubring := ⟨affineX P,hu P hp₀ hp⟩
  let b : (u.valuation F).valuationSubring := ⟨affineX (P+P),hu _ h₂ hp₂⟩
  have hab : residue _ a ≠ residue _ b := by
    rw [← residue_affineX u W P hp₀ (hu P hp₀ hp), ← residue_affineX u W (P+P) h₂ (hu _ h₂ hp₂)]
    intro he
    have h := (affineX_eq_iff (red_ne _ hp₀ hp) (red_ne _ h₂ hp₂)).mp he
    rcases h with h | h
    · have eq := red_inj hpn (AddSubgroup.torsionBy.nsmul_iff.mpr hp₂) h
      exact hp₀ ((add_left_cancel (show P+0 = P+P by simpa using eq)).symm)
    · rw [← map_neg] at h
      have hh := red_inj hpn (AddSubgroup.torsionBy.nsmul_iff.mpr (by simp [hp])) h
      exact h₃ (by calc
        (P+P)+P = (P+P)+(-(P+P)) := congrArg ((P+P)+·) hh
        _ = 0 := add_neg_cancel _)
  have hv : v (affineX P - affineX (P+P)) = 1 := by
    have hm : a-b ∉ IsLocalRing.maximalIdeal (u.valuation F).valuationSubring := by
      intro h
      exact sub_ne_zero.mpr hab (by rw [← map_sub]; exact ((residue_eq_zero_iff _).mpr h))
    exact le_antisymm (a-b).property (le_of_not_gt fun h => hm ((Valuation.mem_maximalIdeal_iff _ _).mpr h))
  rw [markedXRatio,map_div₀,hv,div_one]
  exact ((u.valuation F).map_sub _ _).trans (max_le (hu P hp₀ hp) (hu Q hq₀ hq))

end Reduction
private theorem ratio_change (W : WeierstrassCurve F) (C : VariableChange F)
    (P Q : (C • W).toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0) (h₂ : P+P ≠ 0) :
    markedXRatio (addEquivVariableChange W C P) (addEquivVariableChange W C Q) =
      markedXRatio P Q := by
  let e := addEquivVariableChange W C
  have hx (A : (C • W).toAffine.Point) (h : A ≠ 0) :
      affineX (e A) = (C.u : F)^2 * affineX A + C.r := by
    cases A with
    | zero => exact (h rfl).elim
    | some => rfl
  change markedXRatio (e P) (e Q) = _
  rw [markedXRatio, ← map_add, hx P hp, hx Q hq, hx _ h₂]
  exact affineCoordinateRatio_eq _ _ _ _ _ (pow_ne_zero _ C.u.ne_zero)

private theorem good_integral_ratio {S L : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Field L] [Algebra S L] [IsFractionRing S L]
    (V : WeierstrassCurve L) [V.IsElliptic] (hgood : V.HasGoodReduction S)
    {n : ℕ} (hn : IsUnit (n : S)) (P Q : V.toAffine.Point)
    (hp : n • P = 0) (hq : n • Q = 0) (hq₀ : Q ≠ 0)
    (h₂ : P + P ≠ 0) (h₃ : P + P + P ≠ 0) :
    IsLocalization.IsInteger S (markedXRatio P Q) := by
  let u := IsDiscreteValuationRing.maximalIdeal S
  let v := u.valuation L
  have := hgood.toIsMinimal
  let i : S →+* v.valuationSubring := (algebraMap S L).codRestrict _ (fun x => u.valuation_le_one x)
  let : WeierstrassCurve.IsIntegral v.valuationSubring V := by
    refine ⟨(integralModel S V).map i, ?_⟩
    exact (baseChange_integralModel_eq S V).symm
  let : (integralModel v.valuationSubring V).IsElliptic := by
    constructor
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro h
    have H := (Valuation.mem_maximalIdeal_iff _ _).mp h
    rw [← ValuationSubring.algebraMap_apply, integralModel_Δ_eq] at H
    exact H.ne hgood.goodReduction
  have hv := valuation_markedXRatio_le_one u V (IsLocalRing.notMem_maximalIdeal.mpr hn)
    P Q hp hq hq₀ h₂ h₃
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one L
  intro w
  have hw : w = u := by ext1; exact IsLocalRing.eq_maximalIdeal w.isMaximal
  rwa [hw]

universe u

/-- At every discrete valuation where j is integral and n is invertible, the
coordinate ratio of marked n-torsion points is integral, including when the
given Weierstrass equation has bad reduction. -/
theorem isInteger_markedXRatio_of_isInteger_j {S L : Type u} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Field L] [Algebra S L] [IsFractionRing S L]
    (W : WeierstrassCurve L) [W.IsElliptic] (hj : IsLocalization.IsInteger S W.j)
    {n : ℕ} (hn : IsUnit (n : S)) (P Q : W.toAffine.Point)
    (hp : n • P = 0) (hq : n • Q = 0) (hq₀ : Q ≠ 0)
    (h₂ : P + P ≠ 0) (h₃ : P + P + P ≠ 0) :
    IsLocalization.IsInteger S (markedXRatio P Q) := by
  obtain ⟨E, _, _, _, A, _, _, _, _, _, _, _, hSA, hgood⟩ :=
    hasPotentialGoodReduction_of_isInteger_j S hj
  refine TauCeti.ValuationRing.isInteger_of_isInteger_algebraMap (IsFractionRing.injective A E)
    hSA ?_
  let f := algebraMap L E
  let V := W.baseChange E
  let : V.IsElliptic := by dsimp [V,WeierstrassCurve.baseChange]; infer_instance
  let m : W.toAffine.Point →+ V.toAffine.Point :=
    { toFun := mapAlong f f.injective
      map_zero' := mapAlong_zero _ _
      map_add' := mapAlong_add _ _ }
  obtain ⟨C, hC⟩ := V.exists_smul_eq_minimal A
  have hg : (C • V).HasGoodReduction A := hC ▸ hgood
  let e := addEquivVariableChange V C
  let t := e.symm.toAddMonoidHom.comp m
  have ht : Function.Injective t := e.symm.injective.comp (mapAlong_injective f f.injective (W := W))
  have ht₂ : t P + t P ≠ 0 := by rw [← map_add]; exact fun h => h₂ (ht (h.trans t.map_zero.symm))
  have ht₃ : t P + t P + t P ≠ 0 := by rw [← map_add, ← map_add]; exact fun h => h₃ (ht (h.trans t.map_zero.symm))
  have htP : t P ≠ 0 := by intro h; exact ht₂ (by simp [h])
  have htQ : t Q ≠ 0 := fun h => hq₀ (ht (h.trans t.map_zero.symm))
  have h := good_integral_ratio (C • V) hg (n := n) (by simpa using hn.map (algebraMap S A))
    (t P) (t Q) (by rw [← map_nsmul, hp,t.map_zero]) (by rw [← map_nsmul,hq,t.map_zero])
    htQ ht₂ ht₃
  rw [← ratio_change V C _ _ htP htQ ht₂] at h
  change IsLocalization.IsInteger A (markedXRatio (e (e.symm (m P))) (e (e.symm (m Q)))) at h
  simp only [e.apply_symm_apply] at h
  change IsLocalization.IsInteger A (markedXRatio (mapAlong f f.injective P) (mapAlong f f.injective Q)) at h
  rwa [markedXRatio_mapAlong] at h

#print axioms isInteger_markedXRatio_of_isInteger_j

end
end IgusaTameGenus
