import IgusaTameActionPairing
import IgusaComponentTower

/-! # Restricting the tame action to a connected modular component -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaFullLevelUniversal IgusaPrincipalMass NajmanSupersingular
open scoped MatrixGroups

namespace IgusaTameAction

noncomputable section

universe u

variable {K : Type u} [Field K] {N : ℕ} [NeZero N]
variable (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (x : fullLevelScheme K N)

private abbrev gl (g : SL(2, ZMod N)) := Matrix.SpecialLinearGroup.toGL g

/-- It suffices to check stability of the chosen component at its marked point. -/
def StabilizesComponent : Prop :=
  ∀ g : SL(2, ZMod N), (schemeIso hN hlevel (gl g)).hom x ∈ componentOpen K N hN hlevel x

/-- Inversion identifies a right-action group with the usual left-action convention. -/
def slInvOp (N : ℕ) : SL(2, ZMod N) →* SL(2, ZMod N)ᵐᵒᵖ where
  toFun g := MulOpposite.op g⁻¹
  map_one' := by simp
  map_mul' g h := by simp [mul_inv_rev, MulOpposite.op_mul]

private def connectedComponentPerm : Aut (fullLevelScheme K N) →*
    Equiv.Perm (ConnectedComponents (fullLevelScheme K N)) where
  toFun a := {
    toFun := a.asIso.hom.continuous.connectedComponentsMap
    invFun := a.asIso.inv.continuous.connectedComponentsMap
    left_inv := fun y ↦ by
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe y
      exact congrArg (fun f : fullLevelScheme K N ⟶ fullLevelScheme K N ↦
        ConnectedComponents.mk (f z)) a.asIso.hom_inv_id
    right_inv := fun y ↦ by
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe y
      exact congrArg (fun f : fullLevelScheme K N ⟶ fullLevelScheme K N ↦
        ConnectedComponents.mk (f z)) a.asIso.inv_hom_id }
  map_one' := by
    apply Equiv.ext
    intro y
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe y
    rfl
  map_mul' a b := by
    apply Equiv.ext
    intro y
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe y
    rfl

/-- The actual tame group acts by permutations of the connected components. -/
def connectedComponentAction : SL(2, ZMod N) →*
    Equiv.Perm (ConnectedComponents (fullLevelScheme K N)) :=
  connectedComponentPerm.comp ((slAction hN hlevel).comp (slInvOp N))

@[simp] theorem connectedComponentAction_apply_mk (g : SL(2, ZMod N)) :
    connectedComponentAction hN hlevel g (ConnectedComponents.mk x) =
      ConnectedComponents.mk ((schemeIso hN hlevel (gl g⁻¹)).hom x) :=
  rfl

/-- A trivial permutation action stabilizes every connected modular component. -/
theorem stabilizesComponent_of_componentAction_eq_one
    (h : ∀ g, connectedComponentAction hN hlevel g = 1) :
    StabilizesComponent hN hlevel x := by
  intro g
  have H := congrArg (fun e : Equiv.Perm (ConnectedComponents (fullLevelScheme K N)) ↦
    e (ConnectedComponents.mk x)) (h g⁻¹)
  rw [connectedComponentAction_apply_mk, inv_inv] at H
  have hv := ConnectedComponents.coe_eq_coe'.mp H
  change _ ∈ (componentOpen K N hN hlevel x : Set (fullLevelScheme K N))
  rwa [componentOpen_coe]

/-- The full-level action restricts along the selected connected open. -/
def componentMap (hs : StabilizesComponent hN hlevel x) (g : SL(2, ZMod N)) :
    component K N hN hlevel x ⟶ component K N hN hlevel x :=
  let i := componentInclusion K N hN hlevel x
  let e := schemeIso hN hlevel (gl g)
  IsOpenImmersion.lift i (i ≫ e.hom) (by
    rintro _ ⟨y, rfl⟩
    have hy : i y ∈ (componentOpen K N hN hlevel x : Set (fullLevelScheme K N)) := y.property
    rw [componentOpen_coe] at hy
    have hx : e.hom x ∈ connectedComponent x := by
      have h := hs g
      change e.hom x ∈ (componentOpen K N hN hlevel x : Set (fullLevelScheme K N)) at h
      rwa [componentOpen_coe] at h
    have hv : e.hom (i y) ∈ connectedComponent (e.hom x) :=
      e.hom.homeomorph.image_connectedComponent x ▸ ⟨i y, hy, rfl⟩
    have hmem : e.hom (i y) ∈ (componentOpen K N hN hlevel x : Set (fullLevelScheme K N)) := by
      rwa [componentOpen_coe, connectedComponent_eq hx]
    exact ⟨⟨_, hmem⟩, rfl⟩)

@[reassoc] theorem componentMap_over (hs : StabilizesComponent hN hlevel x) (g : SL(2, ZMod N)) :
    componentMap hN hlevel x hs g ≫ componentInclusion K N hN hlevel x =
      componentInclusion K N hN hlevel x ≫ (schemeIso hN hlevel (gl g)).hom :=
  IsOpenImmersion.lift_fac _ _ _

@[simp] theorem componentMap_one (hs : StabilizesComponent hN hlevel x) :
    componentMap hN hlevel x hs 1 = 𝟙 _ := by
  apply (cancel_mono (componentInclusion K N hN hlevel x)).mp
  simp [componentMap_over]

theorem componentMap_mul (hs : StabilizesComponent hN hlevel x) (g h : SL(2, ZMod N)) :
    componentMap hN hlevel x hs (g * h) =
      componentMap hN hlevel x hs g ≫ componentMap hN hlevel x hs h := by
  apply (cancel_mono (componentInclusion K N hN hlevel x)).mp
  simp only [Category.assoc, componentMap_over, componentMap_over_assoc, map_mul, schemeIso_mul]

/-- On a stable connected component the tame marking action is by automorphisms. -/
def componentIso (hs : StabilizesComponent hN hlevel x) (g : SL(2, ZMod N)) :
    component K N hN hlevel x ≅ component K N hN hlevel x where
  hom := componentMap hN hlevel x hs g
  inv := componentMap hN hlevel x hs g⁻¹
  hom_inv_id := by rw [← componentMap_mul, mul_inv_cancel, componentMap_one]
  inv_hom_id := by rw [← componentMap_mul, inv_mul_cancel, componentMap_one]

private abbrev inclusionFamily :=
  (universalFamily K N hN hlevel).baseChangeFunctorHom
    (Over.mk (componentInclusion K N hN hlevel x))

/-- The restricted base map carries an actual pointed change of the elliptic family. -/
def componentFamilyMap (hs : StabilizesComponent hN hlevel x) (g : SL(2, ZMod N)) :
    componentFamily K N hN hlevel x ⟶ componentFamily K N hN hlevel x :=
  let i := inclusionFamily hN hlevel x
  EllObj.Hom.lift i (i ≫ familyMap hN hlevel (gl g)) (componentMap hN hlevel x hs g)
    (componentMap_over hN hlevel x hs g)

@[simp] theorem componentFamilyMap_base (hs : StabilizesComponent hN hlevel x) (g : SL(2, ZMod N)) :
    (componentFamilyMap hN hlevel x hs g).base = componentMap hN hlevel x hs g := rfl

@[reassoc] theorem componentFamilyMap_comp (hs : StabilizesComponent hN hlevel x)
    (g : SL(2, ZMod N)) :
    componentFamilyMap hN hlevel x hs g ≫ inclusionFamily hN hlevel x =
      inclusionFamily hN hlevel x ≫ familyMap hN hlevel (gl g) :=
  EllObj.Hom.lift_comp _ _ _ _

@[simp] theorem componentFamilyMap_one (hs : StabilizesComponent hN hlevel x) :
    componentFamilyMap hN hlevel x hs 1 = 𝟙 _ := by
  symm
  refine EllObj.Hom.eq_lift _ _ _ (componentMap_over hN hlevel x hs 1) _ ?_ ?_
  · simp
  · change 𝟙 _ = componentMap hN hlevel x hs 1
    rw [componentMap_one]

theorem componentFamilyMap_mul (hs : StabilizesComponent hN hlevel x)
    (g h : SL(2, ZMod N)) :
    componentFamilyMap hN hlevel x hs (g * h) =
      componentFamilyMap hN hlevel x hs g ≫ componentFamilyMap hN hlevel x hs h := by
  symm
  refine EllObj.Hom.eq_lift _ _ _ (componentMap_over hN hlevel x hs (g * h)) _ ?_ ?_
  · simp only [Category.assoc, componentFamilyMap_comp, componentFamilyMap_comp_assoc, map_mul,
      familyMap_mul]
  · change componentMap hN hlevel x hs g ≫ componentMap hN hlevel x hs h =
      componentMap hN hlevel x hs (g * h)
    exact (componentMap_mul hN hlevel x hs g h).symm

variable [IsSepClosed K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
variable (β : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W)))

/-- If all geometric markings of the same pairing on the marked curve belong to the
chosen component, then the determinant-one action stabilizes that component. -/
theorem stabilizesComponent_of_pairing
    (hc : ∀ γ : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W)),
      fullLevelWeilPairing W N hN γ = fullLevelWeilPairing W N hN β →
      classifyFullLevel γ (closedPoint K) ∈
        componentOpen K N hN hlevel (classifyFullLevel β (closedPoint K))) :
    StabilizesComponent hN hlevel (classifyFullLevel β (closedPoint K)) := by
  intro g
  have H := congrArg (fun f : Spec (.of K) ⟶ fullLevelScheme K N ↦ f (closedPoint K))
    (classify_changeMark hN hlevel (gl g) β)
  exact Eq.mp (congrArg (· ∈ componentOpen K N hN hlevel (classifyFullLevel β (closedPoint K))) H)
    (hc _ (pairing_changeMark_sl W hN g β))

#print axioms connectedComponentAction
#print axioms componentFamilyMap_mul
#print axioms stabilizesComponent_of_pairing

end
end IgusaTameAction
