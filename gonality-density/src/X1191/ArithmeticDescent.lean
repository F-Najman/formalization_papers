import X1191.AnalyticFixedField
import X1191.DiamondDegree
import X1191.FourierRational
import Mathlib.Algebra.Algebra.Hom.Rat

/-! The arithmetic marked-point field after extension of constants to ℂ. -/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup MulOpposite TauCeti
open TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open scoped MatrixGroups IntermediateField

namespace X1191.ArithmeticDescent
open AnalyticFixedField ModularFields
noncomputable section

private abbrev G := GL (Fin 2) (ZMod 191)
private abbrev H := GL2Mirabolic (ZMod 191)
private abbrev A := H.map action
private abbrev M := FieldOf (Gamma 191)
private abbrev red : SL(2,ℤ) →* SL(2,ZMod 191) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 191))

/-- The arithmetic field of marked points inside the full-level complex function field. -/
def intoFull : XOne →+* M := (modularFunctionField 191).subtype.comp XOne.subtype

private theorem fixed_iff_mem (g : G) :
    (∀ x : XOne, action g (x : FullField) = x) ↔ action g ∈ A := by
  let _ : Finite A := Finite.of_surjective _ (action.subgroupMap_surjective H)
  constructor
  · intro hf
    let f : FullField ≃ₐ[XOne] FullField := AlgEquiv.ofRingEquiv (f := action g) hf
    obtain ⟨u, hu⟩ := FixedPoints.toAlgAut_surjective A FullField f
    exact (show (u.val : FullField ≃+* FullField) = action g from
      RingEquiv.ext fun x ↦ congrArg (fun t : FullField ≃ₐ[XOne] FullField ↦ t x) hu) ▸ u.property
  · intro hg x
    exact x.property (⟨_,hg⟩ : A)

private theorem modular_restriction (γ : SL(2,ℤ)) (x : FullField) :
    unop (modularFunctionAction 191 γ) (x : M) =
      ((action ((mapGL (ZMod 191) γ)⁻¹) x : FullField) : M) := by
  have hact : action ((mapGL (ZMod 191) γ)⁻¹) =
      unop (modularFunctionFieldGLAction 191 (mapGL (ZMod 191) γ)) := by
    change (unop (modularFunctionFieldGLAction 191 ((mapGL (ZMod 191) γ)⁻¹)))⁻¹ = _
    rw [map_inv, unop_inv, inv_inv]
  rw [hact, ← modularFunctionActionZMod_map]
  change _ = ((unop (modularFunctionFieldGLAction 191 (red γ : SL(2,ZMod 191)).toGL) x : FullField) : M)
  rw [modularFunctionFieldGLAction_toGL, coe_unop_modularFunctionFieldActionZMod_apply]

private theorem arithmetic_fixed (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma1 191) (x : XOne) :
    unop (modularFunctionAction 191 γ) (intoFull x) = intoFull x := by
  change unop (modularFunctionAction 191 γ) ((x.val : FullField) : M) = _
  rw [modular_restriction]
  have hg : mapGL (ZMod 191) γ ∈ H := by
    change γ ∈ H.comap (mapGL (ZMod 191))
    rwa [comap_mapGL_GL2Mirabolic]
  exact congrArg (fun t : FullField ↦ (t : M)) ((fixed_iff_mem _).mpr
    (Subgroup.mem_map_of_mem _ (H.inv_mem hg)) x)

private theorem signed_of_fixes (γ : SL(2,ℤ))
    (hf : ∀ x : XOne, unop (modularFunctionAction 191 γ) (intoFull x) = intoFull x) :
    γ ∈ Gamma1 191 ∨ -γ ∈ Gamma1 191 := by
  let g := mapGL (ZMod 191) γ
  have ha : action g⁻¹ ∈ A := (fixed_iff_mem _).mp <| by
    intro x
    apply Subtype.ext
    exact (modular_restriction γ x.val).symm.trans (hf x)
  have hfwd : action g ∈ A := by simpa using A.inv_mem ha
  obtain ⟨a, ha, he⟩ := hfwd
  have hk : a⁻¹ * g = 1 ∨ a⁻¹ * g = -1 :=
    (action_eq_one _).mp (by rw [map_mul, map_inv, he, inv_mul_cancel])
  have hm : g ∈ H ∨ -g ∈ H := by
    rcases hk with h | h
    · exact .inl ((inv_mul_eq_one.mp h) ▸ ha)
    · have heq := (inv_mul_eq_iff_eq_mul.mp h)
      simp only [mul_neg, mul_one] at heq
      simpa [heq] using (Or.inr ha : -a ∈ H ∨ a ∈ H)
  rw [← comap_mapGL_GL2Mirabolic]
  change mapGL (ZMod 191) γ ∈ H ∨ mapGL (ZMod 191) (-γ) ∈ H
  simpa [g] using hm

/-- Pullback on meromorphic functions from Γ₁(191) to the full-level curve. -/
abbrev levelMap := Subgroup.compactifiedQuotientComap
  (Subgroup.map_mono (Gamma_le_Gamma1 191) : (Gamma 191).map sl2zToPSL2R ≤ (Gamma1 191).map sl2zToPSL2R)

private def markedJ : XOne :=
  let J₁ := (⟨ModularGroup.jMeromorphicFunction, ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩ :
    coeffSubfield ModularGroup.cuspDatumInfty ⊥)
  ⟨modularFunctionFieldMapOfLevelOne 191 J₁, by
    rintro ⟨_, γ, _, rfl⟩
    change (unop (modularFunctionFieldGLAction 191 γ))⁻¹ _ = _
    rw [← unop_inv, ← map_inv, unop_modularFunctionFieldGLAction_modularFunctionFieldMapOfLevelOne]⟩

/-- After adjoining all complex constants the arithmetic marked-point field generates
the complete meromorphic function field of the analytic Γ₁(191) quotient. Both fields
are compared via their canonical embeddings on the full-level curve. -/
theorem adjoin_range_eq_levelMap :
    IntermediateField.adjoin ℂ (Set.range intoFull) = levelMap.fieldRange := by
  let B := (modularFunctionActionZMod 191).range.unop
  let T := IntermediateField.fixedField B
  let S := Set.range intoFull
  have hj : T ≤ IntermediateField.adjoin ℂ S := by
    rw [show T = ℂ⟮(modularFunctionJ 191 ⊥ : M)⟯ from
      (adjoin_coe_modularFunctionJ_eq_fixedField 191 ⊥).symm,
      IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin ℂ S ⟨markedJ, rfl⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x,rfl⟩
    exact (range_iff (Gamma_le_Gamma1 191) _).mpr fun γ hγ ↦ arithmetic_fixed γ hγ x
  · intro F hF
    have fixed := (range_iff (Gamma_le_Gamma1 191) F).mp hF
    have hsc : (IntermediateField.adjoin T S).restrictScalars ℂ = IntermediateField.adjoin ℂ S := by
      rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_eq_right.mpr hj]
    change F ∈ IntermediateField.adjoin ℂ S
    rw [← hsc]
    change F ∈ IntermediateField.adjoin T S
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin T S),
      IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨t, rfl⟩ := FixedPoints.toAlgAut_surjective B M f
    obtain ⟨g, hg⟩ := t.property
    obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := 191) g
    have hact : (t.val : M ≃ₐ[ℂ] M) = unop (modularFunctionAction 191 γ) := by
      rw [← modularFunctionActionZMod_map, hg, unop_op]
    have hfix (x : XOne) : unop (modularFunctionAction 191 γ) (intoFull x) = intoFull x := by
      rw [← hact]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hf _ <|
        IntermediateField.subset_adjoin T S ⟨x,rfl⟩
    change t.val F = F
    rw [hact]
    rcases signed_of_fixes γ hfix with hγ | hγ
    · exact fixed γ hγ
    · simpa only [modularFunctionAction_neg] using fixed (-γ) hγ

private def toRange : XOne →+* levelMap.fieldRange :=
  intoFull.codRestrict levelMap.fieldRange.toSubfield fun x ↦ by
    exact (range_iff (Gamma_le_Gamma1 191) _).mpr fun γ hγ ↦ arithmetic_fixed γ hγ x

private def onGammaOne : XOne →+* FieldOf (Gamma1 191) :=
  levelMap.equivFieldRange.symm.toRingHom.comp toRange

private theorem onGammaOne_spec (x : XOne) : levelMap (onGammaOne x) = intoFull x := by
  exact congrArg Subtype.val (levelMap.equivFieldRange.apply_symm_apply (toRange x))

set_option linter.concreteInstances false
variable [Algebra ℚ (FieldOf CuspCount.group)]

/-- The canonical arithmetic embedding into the compact Γ¹(191) function field, using
S-conjugation to transport the marked-point convention. -/
def embedding : XOne →ₐ[ℚ] FieldOf CuspCount.group :=
  (toGammaOne.symm.toRingHom.comp onGammaOne).toRatAlgHom

/-- Pulling back the marked-point meromorphic function in the Γ₁ convention
recovers the original arithmetic function at full level. -/
theorem embedding_spec (x : XOne) : levelMap (toGammaOne (embedding x)) = intoFull x := by
  change levelMap (toGammaOne (toGammaOne.symm (onGammaOne x))) = _
  rw [toGammaOne.apply_symm_apply, onGammaOne_spec]

/-- Pull the paper's Γ¹-convention function to the principal level. -/
abbrev upperLevelMap := Subgroup.compactifiedQuotientComap
  (Subgroup.map_mono principal_le_upper : (Gamma 191).map sl2zToPSL2R ≤ CuspCount.group.map sl2zToPSL2R)

theorem embedding_at_infty (x : XOne) : upperLevelMap (embedding x) =
    unop (modularFunctionAction 191 ModularGroup.S) (intoFull x) := by
  apply meromorphicFunction_ext
  intro τ
  rw [modularFunctionAction_apply_ofQuotient]
  have h := congrArg (fun F : M ↦ F (ofQuotient (Quotient.mk _ (ModularGroup.S • τ))))
    (embedding_spec x)
  simp only [upperLevelMap, levelMap, toGammaOne, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk,
    Subgroup.compactifiedQuotientConjComap_apply, Subgroup.compactifiedQuotientConj_ofQuotient,
    Subgroup.quotientConjHomeomorph_mk, UpperHalfPlane.sl2zToPSL2R_smul,
    ← mul_smul, ModularGroup.S_mul_S_eq, ModularGroup.SL_neg_smul, one_smul] at h ⊢
  exact h

/-- Functions in the arithmetic marked-point field have rational Laurent coefficients
at infinity for the marking τ/191; coefficients are read at width 191. -/
theorem embedding_fourier_rational (x : XOne) :
    upperLevelMap (embedding x) ∈ coeffSubfield (cuspDatumInftyGamma 191) ⊥ := by
  rw [embedding_at_infty]
  have hc := FourierRational.coeff_rational x.val (fun g hg ↦ by
    have ht := x.property (⟨_, Subgroup.mem_map_of_mem action (H.inv_mem hg)⟩ : A)
    change (unop (modularFunctionFieldGLAction 191 g⁻¹))⁻¹ x.val = x.val at ht
    simpa only [map_inv, unop_inv, inv_inv] using ht)
  change unop (modularFunctionAction 191 ModularGroup.S) (x.val : M) ∈ _
  rw [modular_restriction]
  change ((unop (modularFunctionFieldGLAction 191 FourierRational.changeBasis⁻¹))⁻¹ x.val : M) ∈ _
  simpa only [map_inv, unop_inv, inv_inv] using hc

/-- The complex meromorphic field of Γ¹(191) is generated over ℂ by the arithmetic field. -/
theorem adjoin_range_embedding : IntermediateField.adjoin ℂ (Set.range embedding) = ⊤ := by
  let φ := levelMap.comp toGammaOne.toAlgHom
  apply IntermediateField.map_injective φ
  rw [IntermediateField.adjoin_map, IntermediateField.map_top]
  have hr : φ '' Set.range embedding = Set.range intoFull := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext embedding_spec)
  rw [hr, adjoin_range_eq_levelMap]
  change levelMap.fieldRange = (levelMap.comp toGammaOne.toAlgHom).fieldRange
  rw [← AlgHom.map_fieldRange, AlgEquiv.fieldRange_eq_top, IntermediateField.map_top]

#print axioms adjoin_range_eq_levelMap
#print axioms adjoin_range_embedding

end
end X1191.ArithmeticDescent
