import IgusaAllTameJMap
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-! # The poles of the elliptic j-invariant on a fine marked component -/
open TauCeti IgusaMarkedTower IgusaGonality IgusaAuxiliaryCurve
open scoped IntermediateField

namespace IgusaModularDegree
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private theorem pole_iff_restrict_infty (x : L) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ L] (P : Place K L) :
    P.ord x < 0 ↔ ((P.restrict K K⟮x⟯).map (RatFunc.algEquivOfTranscendental x hx).symm) = Place.infty K := by
  let a := RatFunc.algEquivOfTranscendental x hx
  have h : algebraMap K⟮x⟯ L (a RatFunc.X) = x := RatFunc.algEquivOfTranscendental_X x hx
  rw [← Place.X_notMem_integers_iff_eq_infty, Place.mem_integers_map_iff]
  change P.ord x < 0 ↔ a RatFunc.X ∉ (P.restrict K K⟮x⟯).integers
  rw [Place.mem_integers_restrict_iff, h, Place.mem_integers_iff_ord_nonneg, not_le]

private theorem poles_same_restriction (x : L) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ L] {P Q : Place K L} (hP : P.ord x < 0) :
    Q.ord x < 0 ↔ Q.restrict K K⟮x⟯ = P.restrict K K⟮x⟯ := by
  let a := RatFunc.algEquivOfTranscendental x hx
  rw [pole_iff_restrict_infty x hx, ← (pole_iff_restrict_infty x hx P).mp hP]
  exact ⟨fun h => by simpa only [a, Place.map_map_symm] using congrArg (Place.map a) h, congrArg _⟩

private theorem pole_order (x : L) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ L] (P : Place K L) (hP : P.ord x < 0) :
    P.ord x = -(Place.ramificationIdx K⟮x⟯ P : ℤ) := by
  let a := RatFunc.algEquivOfTranscendental x hx
  have h := (pole_iff_restrict_infty x hx P).mp hP
  have h₁ := congrArg (fun Q : Place K (RatFunc K) => Q.ord RatFunc.X) h
  rw [Place.ord_map, Place.ord_infty, RatFunc.intDegree_X] at h₁
  have h₂ := Place.ord_algebraMap_restrict K K⟮x⟯ P (a RatFunc.X)
  rw [show algebraMap K⟮x⟯ L (a RatFunc.X) = x from RatFunc.algEquivOfTranscendental_X x hx] at h₂
  rw [h₂, show (P.restrict K K⟮x⟯).ord (a RatFunc.X) = -1 from h₁, mul_neg, mul_one]

variable [IsAlgClosed K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p] (T : Mark K p N)

private local instance tameJ_finite : FiniteDimensional K⟮tameJ T⟯ T.base.functionField := by
  rw [tameJ_fixedField]
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  exact inferInstanceAs (FiniteDimensional (FixedPoints.subfield ρ.range T.base.functionField) T.base.functionField)

private theorem tameJ_transcendental : Transcendental K (tameJ T) := by
  intro h
  let : Algebra.IsAlgebraic K K⟮tameJ T⟯ := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  let : Algebra.IsAlgebraic K⟮tameJ T⟯ T.base.functionField := ⟨(tameJ_isGalois T).to_normal.isAlgebraic⟩
  let : Algebra.IsAlgebraic K T.base.functionField := Algebra.IsAlgebraic.trans K K⟮tameJ T⟯ _
  obtain ⟨z,hz⟩ := T.base_oneVariable.exists_transcendental
  exact hz (Algebra.IsAlgebraic.isAlgebraic z)

/-- The poles of j all lie in a single orbit under the Galois group. -/
theorem tameJ_poles_transitive (P Q : Place K T.base.functionField)
    (hP : P.ord (tameJ T) < 0) (hQ : Q.ord (tameJ T) < 0) :
    ∃ σ : T.base.functionField ≃ₐ[K⟮tameJ T⟯] T.base.functionField, σ • P = Q := by
  let : IsGalois K⟮tameJ T⟯ T.base.functionField := tameJ_isGalois T
  apply Place.exists_smul_eq_of_restrict_eq
  exact ((poles_same_restriction _ (tameJ_transcendental T) hP).mp hQ).symm

/-- Changing the actual full marking carries any pole of j to any other pole. -/
theorem tameJ_poles_change_of_marking (P Q : Place K T.base.functionField)
    (hP : P.ord (tameJ T) < 0) (hQ : Q.ord (tameJ T) < 0) :
    ∃ g : LevelGroup p 0 N, P.map (T.tameFieldAction (Theorem12.tameComponent_stable T) g) = Q := by
  obtain ⟨σ,hσ⟩ := tameJ_poles_transitive T P Q hP hQ
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  have hm : σ.restrictScalars K ∈ ρ.range := by
    rw [← IntermediateField.fixingSubgroup_fixedField_of_finite ρ.range,
      show IntermediateField.fixedField ρ.range = K⟮tameJ T⟯ from (tameJ_fixedField T).symm,
      IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    exact σ.commutes (⟨a,ha⟩ : K⟮tameJ T⟯)
  obtain ⟨g,hg⟩ := hm
  exact ⟨g, (congrArg (fun f => P.map f) hg).trans hσ⟩

/-- The number of j-poles times the pole order at any one of them is the principal degree. -/
theorem tameJ_pole_count_mul_order (P : Place K T.base.functionField) (hP : P.ord (tameJ T) < 0) :
    ({Q : Place K T.base.functionField | Q.ord (tameJ T) < 0}.ncard : ℤ) * (-P.ord (tameJ T)) =
      (principalIndex N : ℤ) := by
  let x := tameJ T
  let : IsGalois K⟮x⟯ T.base.functionField := tameJ_isGalois T
  have hs : {Q : Place K T.base.functionField | Q.ord x < 0} =
      {Q | Q.restrict K K⟮x⟯ = P.restrict K K⟮x⟯} :=
    Set.ext (fun _ => poles_same_restriction x (tameJ_transcendental T) hP)
  have he := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := K⟮x⟯) P
  have hf := Place.degree_eq_degree_restrict_mul_relativeDegree K K⟮x⟯ P
  rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField T.base_oneVariable] at hf
  have hf' : Place.relativeDegree K K⟮x⟯ P = 1 := Nat.eq_one_of_mul_eq_one_left hf.symm
  rw [hf',mul_one, ← hs,show Module.finrank K⟮x⟯ T.base.functionField = principalIndex N from tameJ_degree T] at he
  rw [pole_order _ (tameJ_transcendental T) P hP, neg_neg]
  exact_mod_cast he

/-- An actual change of marking stabilizing a j-pole has order dividing the pole width. -/
theorem orderOf_dvd_tameJ_pole_width (P : Place K T.base.functionField) (hP : P.ord (tameJ T) < 0)
    (g : LevelGroup p 0 N)
    (hfix : P.map (T.tameFieldAction (Theorem12.tameComponent_stable T) g) = P) :
    orderOf (T.tameFieldAction (Theorem12.tameComponent_stable T) g) ∣ (-P.ord (tameJ T)).toNat := by
  let ρ := T.tameFieldAction (Theorem12.tameComponent_stable T)
  let : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  let S := K⟮tameJ T⟯
  let : IsGalois S T.base.functionField := tameJ_isGalois T
  have hm : ρ g ∈ S.fixingSubgroup := by
    change ρ g ∈ K⟮tameJ T⟯.fixingSubgroup
    rw [tameJ_fixedField T, IntermediateField.fixingSubgroup_fixedField_of_finite ρ.range]
    exact ⟨g,rfl⟩
  let γ : S.fixingSubgroup := ⟨ρ g,hm⟩
  let a := S.fixingSubgroupEquiv γ
  have ha : orderOf a = orderOf (ρ g) := (S.fixingSubgroupEquiv.orderOf_eq γ).trans (by simp [γ])
  have hs : a ∈ MulAction.stabilizer (T.base.functionField ≃ₐ[S] T.base.functionField) P := hfix
  have h := (MulAction.stabilizer _ P).orderOf_dvd_natCard hs
  have hf := Place.degree_eq_degree_restrict_mul_relativeDegree K S P
  rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField T.base_oneVariable] at hf
  rw [ha,Place.stabilizer_eq_decompositionSubgroup,Place.card_decompositionSubgroup,
    Nat.eq_one_of_mul_eq_one_left hf.symm,mul_one] at h
  rw [pole_order _ (tameJ_transcendental T) P hP,neg_neg,Int.toNat_natCast]
  exact h

/-- One pole of full tame width determines the entire geometric fibre over infinity. -/
theorem tameJ_cusp_count_of_pole (P : Place K T.base.functionField) (hw : P.ord (tameJ T) = -(N : ℤ)) :
    {Q : Place K T.base.functionField | Q.ord (tameJ T) < 0}.ncard = principalIndex N / N ∧
    ∀ Q : Place K T.base.functionField, Q.ord (tameJ T) < 0 → Q.ord (tameJ T) = -(N : ℤ) := by
  have hn := NeZero.pos N
  have hP : P.ord (tameJ T) < 0 := by omega
  have hc := tameJ_pole_count_mul_order T P hP
  rw [hw,neg_neg] at hc
  have hc' : {Q : Place K T.base.functionField | Q.ord (tameJ T) < 0}.ncard * N = principalIndex N := by
    exact_mod_cast hc
  constructor
  · rw [← hc', Nat.mul_div_cancel _ hn]
  · intro Q hQ
    obtain ⟨σ,rfl⟩ := tameJ_poles_transitive T P Q hP hQ
    rw [Place.ord_smul]
    have hσ := σ.symm.commutes (IntermediateField.AdjoinSimple.gen K (tameJ T))
    change σ.symm (tameJ T) = tameJ T at hσ
    rw [hσ,hw]

/-- A change of marking transports the Tate pole on one fine component to a pole
of the same width on any other component. -/
theorem tameJ_cusp_count_of_component_pole (h4 : 4 ≤ N) (S : Mark K p N)
    (P : Place K S.base.functionField) (hw : P.ord (tameJ S) = -(N : ℤ)) :
    {Q : Place K T.base.functionField | Q.ord (tameJ T) < 0}.ncard = principalIndex N / N ∧
    ∀ Q : Place K T.base.functionField, Q.ord (tameJ T) < 0 → Q.ord (tameJ T) = -(N : ℤ) := by
  obtain ⟨c,hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) T.tame h4
  obtain ⟨d,hd⟩ := IgusaTameComponents.diagonal_moves_into T.tame T.fine hc T.point S.point
  let δ := IgusaTameComponents.secondDiagonal N d
  let e := IgusaAuxiliaryCommon.tameChangeFieldEquiv T S δ hd
  have hJ : e (tameJ S) = tameJ T := tameJ_naturality T S (IgusaAuxiliaryCommon.changeFamily T S δ hd)
  apply tameJ_cusp_count_of_pole T (P.map e)
  rw [← hJ,Place.ord_map_apply,hw]

/-- One Tate place of width dividing N that is fixed by an order-N change of marking
determines the exact width and number of all geometric j-poles on the component. -/
theorem tameJ_cusp_count_of_inertia (P : Place K T.base.functionField) (hP : P.ord (tameJ T) < 0)
    (hd : (-P.ord (tameJ T)).toNat ∣ N) (g : LevelGroup p 0 N)
    (hg : orderOf (T.tameFieldAction (Theorem12.tameComponent_stable T) g) = N)
    (hfix : P.map (T.tameFieldAction (Theorem12.tameComponent_stable T) g) = P) :
    {Q : Place K T.base.functionField | Q.ord (tameJ T) < 0}.ncard = principalIndex N / N ∧
    ∀ Q : Place K T.base.functionField, Q.ord (tameJ T) < 0 → Q.ord (tameJ T) = -(N : ℤ) := by
  have hN := orderOf_dvd_tameJ_pole_width T P hP g hfix
  rw [hg] at hN
  have hw := Nat.dvd_antisymm hd hN
  exact tameJ_cusp_count_of_pole T P (by omega)

#print axioms tameJ_cusp_count_of_inertia

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- An explicit parameter on a rational component detects a pole of j by its degree at infinity. -/
private theorem pole_of_rational_expression (T : Mark K p N)
    (e : T.base.functionField ≃ₐ[K] RatFunc K) (A B : Polynomial K)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hf : e (tameJ T) = algebraMap (Polynomial K) (RatFunc K) A / algebraMap (Polynomial K) (RatFunc K) B) :
    ∃ P : Place K T.base.functionField, P.ord (tameJ T) = (B.natDegree : ℤ) - A.natDegree := by
  refine ⟨(Place.infty K).map e.symm, ?_⟩
  rw [Place.ord_map, AlgEquiv.symm_symm, hf, Place.ord_infty, RatFunc.intDegree_div
    (by simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne_iff.mpr hA)
    (by simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne_iff.mpr hB),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega

/-- Each Hesse component has four geometric poles of j, each of order three. -/
theorem tameJ_cusps_three (T : Mark K p 3) :
    {P : Place K T.base.functionField | P.ord (tameJ T) < 0}.ncard = 4 ∧
    ∀ P : Place K T.base.functionField, P.ord (tameJ T) < 0 → P.ord (tameJ T) = -3 := by
  obtain ⟨e,he⟩ := IgusaHesseJ.exists_tameJ_equiv T
  have ha := IgusaHesseJ.numerator_natDegree K T.tame
  have hb := IgusaHesseJ.denominator_natDegree K
  obtain ⟨P,hP⟩ := pole_of_rational_expression T e _ _
    (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < (IgusaHesseJ.numerator K).natDegree))
    (IgusaHesseJ.denominator_monic K).ne_zero he
  rw [ha,hb] at hP
  have hh := tameJ_pole_count_mul_order T P (by omega)
  rw [IgusaLevelThreeBinary.principalIndex_three,hP] at hh
  have hc : {Q : Place K T.base.functionField | Q.ord (tameJ T) < 0}.ncard = 4 := by omega
  refine ⟨hc,fun Q hQ => ?_⟩
  have he := tameJ_pole_count_mul_order T Q hQ
  rw [hc,IgusaLevelThreeBinary.principalIndex_three] at he
  omega

/-- Each level-four conic component has six geometric poles of j, each of order four. -/
theorem tameJ_cusps_four (T : Mark K p 4) :
    {P : Place K T.base.functionField | P.ord (tameJ T) < 0}.ncard = 6 ∧
    ∀ P : Place K T.base.functionField, P.ord (tameJ T) < 0 → P.ord (tameJ T) = -4 := by
  have h4 : (4 : K) ≠ 0 := by exact_mod_cast T.tame
  let : NeZero (2 : K) := ⟨fun h => h4 (by rw [show (4 : K) = 2*2 by norm_num,h,zero_mul])⟩
  obtain ⟨e,he⟩ := IgusaLevelFour.exists_equiv_send_tameJ T
  have ha := IgusaLevelFour.jNumerator_natDegree K
  have hb := IgusaLevelFour.jDenominator_natDegree K
  obtain ⟨P,hP⟩ := pole_of_rational_expression T e _ _
    (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < (IgusaLevelFour.jNumerator K).natDegree))
    (IgusaLevelFour.jDenominator_monic K).ne_zero (he.trans (IgusaLevelFour.j_expression K))
  rw [ha,hb] at hP
  have hh := tameJ_pole_count_mul_order T P (by omega)
  rw [principalIndex_four,hP] at hh
  have hc : {Q : Place K T.base.functionField | Q.ord (tameJ T) < 0}.ncard = 6 := by omega
  refine ⟨hc,fun Q hQ => ?_⟩
  have he := tameJ_pole_count_mul_order T Q hQ
  rw [hc,principalIndex_four] at he
  omega

#print axioms tameJ_cusps_three
#print axioms tameJ_cusps_four
#print axioms tameJ_poles_change_of_marking
#print axioms tameJ_poles_transitive
#print axioms tameJ_pole_count_mul_order
end
end IgusaModularDegree
