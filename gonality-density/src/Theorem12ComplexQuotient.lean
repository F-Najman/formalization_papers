import Theorem12CongruenceIndexGeometric
import ModularComplexParametrization

/-! The congruence fixed field of an actual complex principal component. -/

namespace Theorem12

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaGonality IgusaPrincipalMass IgusaFullLevelUniversal IgusaTameAction
open IgusaTameComponents IgusaTameCuspInertia
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} [NeZero N] (h4 : 4 ≤ N) (x : fullLevelScheme ℂ N)

private abbrev h3 := (by decide : 3 ≤ 4).trans h4
private theorem hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)

abbrev complexPrincipalComponent :=
  component ℂ N hN (h3 h4) x

private abbrev inclusion := componentInclusion ℂ N hN (h3 h4) x

private abbrev structureMap :=
  inclusion h4 x ≫ (fullLevelSchemeOver ℂ N hN (h3 h4)).hom

instance complexPrincipalComponent_integral : IsIntegral (complexPrincipalComponent h4 x) :=
  component_integral ℂ N hN (h3 h4) x

instance complexPrincipalComponent_over : (complexPrincipalComponent h4 x).Over (Spec (.of ℂ)) :=
  ⟨structureMap h4 x⟩

private theorem component_oneVariable :
    IsFunctionField ℂ (complexPrincipalComponent h4 x).functionField := by
  let m := structureMap h4 x
  have hm : SmoothOfRelativeDimension 1 m := component_smooth ℂ N hN (h3 h4) x
  let : LocallyOfFiniteType (complexPrincipalComponent h4 x ↘ Spec (.of ℂ)) :=
    (component_finiteType_quasiSeparated ℂ N hN (h3 h4) x).1
  apply (isFunctionField_functionField_iff ℂ).mpr
  exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension m

/-- Determinant-one basis changes preserve the chosen actual complex component. -/
theorem complexPrincipalComponent_stable : StabilizesComponent hN (h3 h4) x := by
  classical
  let : NeZero (N : ℂ) := ⟨hN⟩
  let : ConnectedSpace (NajmanSupersingular.YOneModel.geometricCurve N ℂ) :=
    NajmanSupersingular.YOneModel.geometricCurve_complex_connectedSpace N h4
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ N
  let η := hζ.toRootsOfUnity
  have hη : IsPrimitiveRoot ((η : ℂˣ) : ℂ) N := by
    change IsPrimitiveRoot (((hζ.toRootsOfUnity : rootsOfUnity N ℂ) : ℂˣ) : ℂ) N
    rwa [hζ.val_toRootsOfUnity_coe]
  let c := cuspMarkPoint ℂ N η hη hN
  have hf := cuspMarkPoint_fixed_upper ℂ N η hη hN (h3 h4)
  have hc : DiagonalOrbit hN (h3 h4) c :=
    diagonalOrbit_of_unipotent_fixed hN h4 c hf
  exact stabilizesComponent_of_componentAction_eq_one hN (h3 h4) x
    (componentAction_eq_one_of_diagonalOrbit hN (h3 h4) c hc hf)

private abbrev componentBasisChange (g : SL(2, ZMod N)) :=
  componentIso hN (h3 h4) x (complexPrincipalComponent_stable h4 x) g

/-- The actual complex determinant-one change-of-basis action on rational functions. -/
def complexComponentAction : SL(2, ZMod N) →* ((complexPrincipalComponent h4 x).functionField
    ≃ₐ[ℂ] (complexPrincipalComponent h4 x).functionField) := by
  let : (component ℂ N hN (h3 h4) x).Over (Spec (.of ℂ)) := complexPrincipalComponent_over h4 x
  refine {
    toFun := fun g ↦ {
      __ := (componentBasisChange h4 x g).hom.functionFieldEquiv
      commutes' := fun a ↦ by
        have hh := componentMap_over hN (h3 h4) x (complexPrincipalComponent_stable h4 x) g
        have hs := schemeIso_over (K := ℂ) hN (h3 h4) (Matrix.SpecialLinearGroup.toGL g)
        let : (componentBasisChange h4 x g).hom.IsOver (Spec (.of ℂ)) := ⟨by
          change (componentBasisChange h4 x g).hom ≫ inclusion h4 x ≫
            (fullLevelSchemeOver ℂ N hN (h3 h4)).hom = structureMap h4 x
          exact (Category.assoc ..).symm.trans
            ((congrArg (· ≫ (fullLevelSchemeOver ℂ N hN (h3 h4)).hom) hh).trans
            ((Category.assoc ..).trans (congrArg (inclusion h4 x ≫ ·) hs)))⟩
        exact (componentBasisChange h4 x g).hom.functionFieldMap_algebraMap ℂ a }
    map_one' := ?_
    map_mul' := ?_ }
  · ext z
    change (componentBasisChange h4 x 1).hom.functionFieldMap z = z
    have H : (componentBasisChange h4 x 1).hom = 𝟙 _ := componentMap_one hN (h3 h4) x (complexPrincipalComponent_stable h4 x)
    simp only [H, Scheme.Hom.functionFieldMap_id, CommRingCat.id_apply]
  · intro g h
    ext z
    change (componentBasisChange h4 x (g*h)).hom.functionFieldMap z =
      (componentBasisChange h4 x g).hom.functionFieldMap ((componentBasisChange h4 x h).hom.functionFieldMap z)
    have H : (componentBasisChange h4 x (g*h)).hom =
      (componentBasisChange h4 x g).hom ≫ (componentBasisChange h4 x h).hom :=
      componentMap_mul hN (h3 h4) x (complexPrincipalComponent_stable h4 x) g h
    simp only [H, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]

theorem complexComponentAction_sign :
    complexComponentAction h4 x (-1) = 1 := by
  have H : (componentBasisChange h4 x (-1)).hom = 𝟙 _ := by
    apply (cancel_mono (inclusion h4 x)).mp
    exact (componentMap_over hN (h3 h4) x (complexPrincipalComponent_stable h4 x) (-1)).trans
      ((congrArg (inclusion h4 x ≫ ·) (schemeIso_negOne hN (h3 h4))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  ext z
  change (componentBasisChange h4 x (-1)).hom.functionFieldMap z = z
  simp only [H, Scheme.Hom.functionFieldMap_id, CommRingCat.id_apply]

/-- The invariant field of the original congruence subgroup acting by reduction
and geometric basis change on the selected complex component. -/
abbrev complexCongruenceField (Γ : Subgroup SL(2, ℤ)) :=
  IntermediateField.fixedField ((Γ.map (reduction N)).map (complexComponentAction h4 x))

/-- The complex principal estimate transfers to the actual congruence fixed field. -/
theorem complexCongruence_gonality_lower (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) {c b : ℕ}
    (hbase : c * modularIndex (CongruenceSubgroup.Gamma N) ≤
      b * gonality ℂ (complexPrincipalComponent h4 x).functionField) :
    c * modularIndex Γ ≤ b * gonality ℂ (complexCongruenceField h4 x Γ) := by
  let ρ := complexComponentAction h4 x
  let H := (Γ ⊔ signs ℤ).map (reduction N)
  have hindex : H.index = modularIndex Γ :=
    Subgroup.index_map_eq _ (reduction_surjective N) (hΓ.trans le_sup_left)
  have hsign : (-1 : SL(2, ZMod N)) ∈ H := by
    refine ⟨-1, (le_sup_right : signs ℤ ≤ Γ ⊔ signs ℤ) (Or.inr rfl), ?_⟩
    simp
  have hne : (-1 : SL(2, ZMod N)) ≠ 1 := by
    intro he
    have hz : (-1 : ZMod N) = 1 := by
      simpa using (congrArg (fun g : SL(2, ZMod N) ↦ g.val 0 0) he)
    rcases ZMod.neg_one_eq_one_iff.mp hz with he | he <;> omega
  have hmap : H.map ρ = (Γ.map (reduction N)).map ρ := by
    have hz : ((signs ℤ).map (reduction N)).map ρ = ⊥ := by
      rw [Subgroup.map_map, Subgroup.map_eq_bot_iff]
      intro a ha
      rcases mem_signs.mp ha with rfl | rfl
      · simp [ρ]
      · change ρ (reduction N (-1)) = 1
        rw [show reduction N (-1) = -1 by simp]
        exact complexComponentAction_sign h4 x
    simp only [H, Subgroup.map_sup, hz, sup_bot_eq]
  have hcard : Nat.card SL(2, ZMod N) = 2 * modularIndex (CongruenceSubgroup.Gamma N) := by
    rw [modularIndex_eq_withCenter]
    exact (two_mul_principalIndex_eq_card_SL (h3 h4)).symm
  have hd := quotient_degree_index_le ρ H hsign (complexComponentAction_sign h4 x) hne hcard
  have hh := transfer_lower_bound (component_oneVariable h4 x) ρ H hbase hd
  rw [hindex, hmap] at hh
  exact hh

theorem complexCongruence_gonality_pos (Γ : Subgroup SL(2, ℤ)) :
    0 < gonality ℂ (complexCongruenceField h4 x Γ) := by
  have h := gonality_le_fixedField_degree_mul (component_oneVariable h4 x)
    (complexComponentAction h4 x) (Γ.map (reduction N))
  have hpos := gonality_pos (component_oneVariable h4 x)
  exact Nat.pos_of_ne_zero (fun hz ↦ by
    change gonality ℂ (IntermediateField.fixedField _) = 0 at hz
    rw [hz, mul_zero] at h
    omega)

theorem complexCongruence_bound_of_index_le_sixty (Γ : Subgroup SL(2, ℤ))
    {p : ℕ} (hp : p.Prime) (hindex : modularIndex Γ ≤ 60) :
    (p - 1) * modularIndex Γ ≤ 12 * (p^2+1) * gonality ℂ (complexCongruenceField h4 x Γ) := by
  have hcoef : (p - 1) * 60 ≤ 12 * (p^2+1) := by
    have := hp.two_le
    rcases eq_or_lt_of_le this with h | h
    · subst p
      decide
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ p by omega)
      rw [show 3+k-1 = k+2 by omega]
      nlinarith [Nat.zero_le (k*k)]
  have hgon := Nat.mul_le_mul_left (12 * (p^2+1)) (complexCongruence_gonality_pos h4 x Γ)
  change 12 * (p^2+1) * 1 ≤ _ at hgon
  rw [mul_one] at hgon
  exact (Nat.mul_le_mul_left _ hindex).trans (hcoef.trans hgon)

#print axioms complexPrincipalComponent_stable
#print axioms complexCongruence_gonality_lower
#print axioms complexCongruence_bound_of_index_le_sixty

end
end Theorem12
