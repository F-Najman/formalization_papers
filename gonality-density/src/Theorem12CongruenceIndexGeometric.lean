import Theorem12CongruenceIndex
import IgusaTameQuotientBounds
import IgusaAllTameDescent
import TauCeti.NumberTheory.Modular.Relations

/-! The congruence quotient of the actual geometric tame modular component. -/

namespace Theorem12

open AlgebraicGeometry TauCeti CategoryTheory Matrix
open IgusaGonality IgusaMarkedTower IgusaTameAction IgusaTameComponents
open IgusaTameCuspInertia IgusaFullLevelUniversal IgusaPrincipalMass
open scoped MatrixGroups ModularGroup

noncomputable section

theorem modularIndex_eq_withCenter (Γ : Subgroup SL(2, ℤ)) :
    modularIndex Γ = Γ.withCenter.index := by
  rw [Subgroup.withCenter_def, center_int_eq_signs]
  rfl

variable {M p : ℕ} [NeZero M]

/-- At exponent zero the tame level group projects surjectively to the
determinant-one basis changes. -/
def tameProjection (p M : ℕ) : LevelGroup p 0 M →* SL(2, ZMod M) :=
  MonoidHom.snd _ _

/-- The subgroup of tame marking changes induced by the congruence subgroup
with the sign adjoined. -/
def tameCongruenceGroup (p M : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    Subgroup (LevelGroup p 0 M) :=
  ((Γ ⊔ signs ℤ).map (reduction M)).comap (tameProjection p M)

omit [NeZero M] in
theorem tameCongruenceGroup_sign (Γ : Subgroup SL(2, ℤ)) :
    diagonalSign p 0 M ∈ tameCongruenceGroup p M Γ := by
  apply Subgroup.mem_comap.mpr
  refine ⟨-1, (le_sup_right : signs ℤ ≤ Γ ⊔ signs ℤ) (Or.inr rfl), ?_⟩
  change reduction M (-1) = -1
  simp

theorem tameCongruenceGroup_index (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    (tameCongruenceGroup p M Γ).index = modularIndex Γ := by
  rw [tameCongruenceGroup, Subgroup.index_comap_of_surjective ((Γ ⊔ signs ℤ).map (reduction M))
    (f := tameProjection p M)
    (fun g ↦ ⟨(1, g), rfl⟩), Subgroup.index_map_eq _ (reduction_surjective M)]
  · rfl
  · exact hΓ.trans le_sup_left

/-- The embedding inverse to the exponent-zero projection. -/
def tameInclusion (p M : ℕ) : SL(2, ZMod M) →* LevelGroup p 0 M where
  toFun g := (1, g)
  map_one' := rfl
  map_mul' g h := by
    change (1, g * h) = ((1 : (ZMod (p^0))ˣ) * 1, g * h)
    rw [one_mul]

omit [NeZero M] in
private theorem tameInclusion_projection (g : LevelGroup p 0 M) :
    tameInclusion p M (tameProjection p M g) = g := by
  change (1, g.2) = g
  have : Subsingleton (ZMod (p ^ 0))ˣ := by
    rw [pow_zero]
    infer_instance
  exact Prod.ext (Subsingleton.elim _ _) rfl

omit [NeZero M] in
private theorem tameCongruenceGroup_eq_map (Γ : Subgroup SL(2, ℤ)) :
    tameCongruenceGroup p M Γ = (Γ ⊔ signs ℤ).map ((tameInclusion p M).comp (reduction M)) := by
  rw [← Subgroup.map_map]
  ext g
  constructor
  · intro hg
    exact ⟨tameProjection p M g, hg, tameInclusion_projection g⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha

omit [NeZero M] in
private theorem diagonal_mul_unipotent (d : (ZMod M)ˣ) (r : ZMod M) :
    secondDiagonal M d * upperUnipotent r =
      upperUnipotent (r * (↑d⁻¹ : ZMod M)) * secondDiagonal M d := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secondDiagonal, upperUnipotent, Matrix.mul_apply, Fin.sum_univ_two,
      SpecialLinearGroup.transvection_coe, mul_assoc]

omit [NeZero M] in
private theorem reduction_T_inv :
    SpecialLinearGroup.toGL ((reduction M ModularGroup.T)⁻¹) = upperUnipotent (-1 : ZMod M) := by
  rw [← map_inv, show ModularGroup.T⁻¹ = ModularGroup.T ^ (-1 : ℤ) by simp]
  apply Units.ext
  ext i j
  change (↑((ModularGroup.T ^ (-1 : ℤ)).val i j) : ZMod M) =
    ((upperUnipotent (-1 : ZMod M)).val) i j
  rw [ModularGroup.coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [upperUnipotent, SpecialLinearGroup.transvection_coe]

private theorem action_T_of_diagonalOrbit {K : Type} [Field K]
    (hM : (M : K) ≠ 0) (h3 : 3 ≤ M) (c : fullLevelScheme K M)
    (hc : DiagonalOrbit hM h3 c)
    (hf : ∀ r : ZMod M, (schemeIso hM h3 (upperUnipotent r)).hom c = c) :
    connectedComponentAction hM h3 (reduction M ModularGroup.T) = 1 := by
  ext C
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨d, hd⟩ := hc x
  have he : ConnectedComponents.mk ((diagIso hM h3 d).hom c) = ConnectedComponents.mk x :=
    ConnectedComponents.coe_eq_coe'.mpr hd
  rw [← he, connectedComponentAction_apply_mk]
  change ConnectedComponents.mk ((schemeIso hM h3
    (SpecialLinearGroup.toGL ((reduction M ModularGroup.T)⁻¹))).hom ((diagIso hM h3 d).hom c)) =
    ConnectedComponents.mk ((diagIso hM h3 d).hom c)
  rw [reduction_T_inv]
  have h : (diagIso hM h3 d).hom ≫ (schemeIso hM h3 (upperUnipotent (-1))).hom =
      (schemeIso hM h3 (upperUnipotent ((-1 : ZMod M) * (↑d⁻¹ : ZMod M)))).hom ≫
        (diagIso hM h3 d).hom := by
    unfold diagIso
    rw [← schemeIso_mul, diagonal_mul_unipotent, schemeIso_mul]
  have hh := congrArg (fun f : fullLevelScheme K M ⟶ fullLevelScheme K M ↦ f c) h
  change _ = (diagIso hM h3 d).hom ((schemeIso hM h3 (upperUnipotent _)).hom c) at hh
  rw [hf] at hh
  rw [← Scheme.Hom.comp_apply, hh]

theorem componentAction_eq_one_of_diagonalOrbit {K : Type} [Field K]
    (hM : (M : K) ≠ 0) (h3 : 3 ≤ M) (c : fullLevelScheme K M)
    (hc : DiagonalOrbit hM h3 c)
    (hf : ∀ r : ZMod M, (schemeIso hM h3 (upperUnipotent r)).hom c = c)
    (g : SL(2, ZMod M)) : connectedComponentAction hM h3 g = 1 := by
  let ρ := (connectedComponentAction hM h3).comp (reduction M)
  have hT : ρ ModularGroup.T = 1 := action_T_of_diagonalOrbit hM h3 c hc hf
  have hconj : TauCeti.ModularGroup.tPrime =
      ModularGroup.S * ModularGroup.T⁻¹ * ModularGroup.S⁻¹ := by decide +kernel
  have hT' : ρ TauCeti.ModularGroup.tPrime = 1 := by simp [hconj, hT]
  have hρ : ρ = 1 := TauCeti.ModularGroup.hom_ext_T_tPrime hT hT'
  obtain ⟨a, rfl⟩ := reduction_surjective M g
  exact congrArg (fun f : SL(2, ℤ) →* Equiv.Perm _ ↦ f a) hρ

variable {K : Type} [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (T : Mark K p M)

/-- The determinant-one change-of-basis action stabilizes every geometric
tame component, including every supersingular marked component. -/
theorem tameComponent_stable : T.Stable := by
  by_cases h : M = 3
  · subst M
    exact T.levelThreeStable
  have h4 : 4 ≤ M := by have := T.fine; omega
  classical
  let : NeZero (M : K) := ⟨T.tame⟩
  have hpM := (not_congr (CharP.cast_eq_zero_iff K p M)).mp T.tame
  let : IsIntegral (NajmanSupersingular.YOneModel.geometricCurve M K) :=
    IgusaTameConnected.yOne_integral K p M h4 hpM
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K M
  let η := hζ.toRootsOfUnity
  have hη : IsPrimitiveRoot ((η : Kˣ) : K) M := by
    change IsPrimitiveRoot (((hζ.toRootsOfUnity : rootsOfUnity M K) : Kˣ) : K) M
    rwa [hζ.val_toRootsOfUnity_coe]
  let c := cuspMarkPoint K M η hη T.tame
  have hf := cuspMarkPoint_fixed_upper K M η hη T.tame T.fine
  have hc : DiagonalOrbit T.tame T.fine c :=
    diagonalOrbit_of_unipotent_fixed T.tame h4 c hf
  exact stabilizesComponent_of_componentAction_eq_one T.tame T.fine T.point
    (componentAction_eq_one_of_diagonalOrbit T.tame T.fine c hc hf)

/-- The invariant field for the actual scheme action on the stable component. -/
abbrev tameCongruenceField (hs : T.Stable) (Γ : Subgroup SL(2, ℤ)) :=
  T.tameFixed hs (tameCongruenceGroup p M Γ)

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- The field is also the fixed field of the original congruence group acting
by reduction and actual geometric basis change. -/
theorem tameCongruenceField_eq_fixedField (hs : T.Stable) (Γ : Subgroup SL(2, ℤ)) :
    tameCongruenceField T hs Γ =
      IntermediateField.fixedField
        (Γ.map (((T.tameFieldAction hs).comp (tameInclusion p M)).comp (reduction M))) := by
  unfold tameCongruenceField IgusaMarkedTower.Mark.tameFixed
  rw [tameCongruenceGroup_eq_map, Subgroup.map_map, ← MonoidHom.comp_assoc, Subgroup.map_sup]
  have hsign : (signs ℤ).map (((T.tameFieldAction hs).comp (tameInclusion p M)).comp (reduction M)) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff]
    intro g hg
    rcases mem_signs.mp hg with rfl | rfl
    · simp
    · have h : tameInclusion p M (reduction M (-1)) = diagonalSign p 0 M := by
        rw [show reduction M (-1) = -1 by simp]
        exact tameInclusion_projection (diagonalSign p 0 M)
      exact (congrArg (T.tameFieldAction hs) h).trans (T.tameFieldAction_sign hs)
  rw [hsign, sup_bot_eq]

omit [IsAlgClosed K] [CharP K p] in
/-- A linear lower bound on the gonality of the actual principal component
passes to its congruence fixed field. The geometric sign action supplies the
degree upper bound needed for pullback. -/
theorem tameCongruence_gonality_lower (hs : T.Stable) (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) {c b : ℕ}
    (hbase : c * modularIndex (CongruenceSubgroup.Gamma M) ≤
      b * gonality K T.base.functionField) :
    c * modularIndex Γ ≤ b * gonality K (tameCongruenceField T hs Γ) := by
  rw [← tameCongruenceGroup_index (p := p) Γ hΓ]
  apply T.tame_quotient_lower hs _ (tameCongruenceGroup_sign Γ)
  simpa only [modularIndex_eq_withCenter] using hbase

/-- The lower bound in finite characteristic for the actual congruence fixed
field of any geometric marked component, given the principal-level bound. -/
theorem tameCongruence_theorem12
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma M ≤ Γ)
    (hbase : (p - 1) * modularIndex (CongruenceSubgroup.Gamma M) ≤
      12 * (p ^ 2 + 1) * gonality K T.base.functionField) :
    (p - 1) * modularIndex Γ ≤ 12 * (p ^ 2 + 1) * gonality K
      (tameCongruenceField T (tameComponent_stable T) Γ) :=
  tameCongruence_gonality_lower T (tameComponent_stable T) Γ hΓ hbase

#print axioms tameComponent_stable
#print axioms tameCongruenceField_eq_fixedField
#print axioms tameCongruence_gonality_lower
#print axioms tameCongruence_theorem12

end
end Theorem12
