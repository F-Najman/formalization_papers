import Paper63Standalone71Quotient
import IgusaComponentTransport
import IgusaUniquePlace

/-! # Supersingular ramification on the actual proper Igusa tower -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open IsLocalRing IgusaChartAction
open IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass IgusaProperTameDescent

namespace Paper63
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

variable {K : Type u} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
  [Fact p.Prime] [CharP K p] (T : Mark K p N)

local notation "B" => properBase T
local notation "Z[" n "]" => properCover T n
local notation "q[" n "]" => properProjection T n
local notation "s[" n "]" => properStep T n
local notation "j" => (tameCompactification T).j
local notation "r" => (tameCompactification T).p

section Centre

variable (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom)))
  (hβ : classifyFullLevel β (closedPoint K) ∈ componentOpen K N T.tame T.fine T.point)

private abbrev centre : T.base := ⟨classifyFullLevel β (closedPoint K), hβ⟩

private theorem transport_unique_DVR {X X' Y : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    (e : X ≅ X')
    (f : X → Y) (f' : X' → Y) (he : ∀ x, f' (e.hom x) = f x) (y : Y)
    (z : X') (hz : f' z = y) (hu : ∀ w : X', f' w = y → w = z)
    (hd : IsDiscreteValuationRing (X'.presheaf.stalk z)) :
    ∃ x : X, f x = y ∧ (∀ w : X, f w = y → w = x) ∧
      IsDiscreteValuationRing (X.presheaf.stalk x) := by
  let x := e.inv z
  have hx : e.hom x = z := congrArg (fun t : X' ⟶ X' ↦ t z) e.inv_hom_id
  have hx' : f' (e.hom x) = y := (congrArg f' hx).trans hz
  refine ⟨x, (he x).symm.trans hx', fun w hw ↦ ?_, ?_⟩
  · exact e.hom.injective ((hu _ ((he w).trans hw)).trans hx.symm)
  · have hi : IsIso (e.hom.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp
      (inferInstanceAs (IsOpenImmersion e.hom))).2 x
    have : IsDiscreteValuationRing (X'.presheaf.stalk (e.hom x)) := hx.symm ▸ hd
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (A := X'.presheaf.stalk (e.hom x)) («B» := X.presheaf.stalk x)
      (@asIso _ _ _ _ (e.hom.stalkMap x) hi).commRingCatIsoToRingEquiv

omit [IsAlgClosed K] in
private theorem transport_component_unique_DVR (hN : (N : K) ≠ 0) (h3 : 3 ≤ N)
    (x y : fullLevelScheme K N) (hy : y ∈ componentOpen K N hN h3 x) (n : ℕ)
    [IsIntegral (componentPrimitive K N hN h3 x p n)]
    [IsIntegral (componentPrimitive K N hN h3 y p n)]
    (z : componentPrimitive K N hN h3 y p n)
    (hz : componentInclusion K N hN h3 y (componentPrimitiveMap K N hN h3 y p n z) = y)
    (hu : ∀ w : componentPrimitive K N hN h3 y p n,
      componentInclusion K N hN h3 y (componentPrimitiveMap K N hN h3 y p n w) = y → w = z)
    (hd : IsDiscreteValuationRing ((componentPrimitive K N hN h3 y p n).presheaf.stalk z)) :
    ∃ w : componentPrimitive K N hN h3 x p n,
      componentPrimitiveMap K N hN h3 x p n w = ⟨y, hy⟩ ∧
      (∀ w' : componentPrimitive K N hN h3 x p n,
        componentPrimitiveMap K N hN h3 x p n w' = ⟨y, hy⟩ → w' = w) ∧
      IsDiscreteValuationRing ((componentPrimitive K N hN h3 x p n).presheaf.stalk w) := by
  let e := componentPrimitiveTransportIso K N hN h3 p hy n
  let f (z : componentPrimitive K N hN h3 x p n) :=
    componentInclusion K N hN h3 x (componentPrimitiveMap K N hN h3 x p n z)
  let f' (z : componentPrimitive K N hN h3 y p n) :=
    componentInclusion K N hN h3 y (componentPrimitiveMap K N hN h3 y p n z)
  obtain ⟨w, hw, hw', hDVR⟩ := transport_unique_DVR (Y := fullLevelScheme K N) e f f'
    (componentPrimitiveTransportIso_apply_base K N hN h3 p hy n) y z hz hu hd
  exact ⟨w, Subtype.ext hw, fun w' h ↦ hw' w' (congrArg (componentInclusion K N hN h3 x) h), hDVR⟩

include hss in
private theorem supersingular_affine_unique_regular (n : ℕ) :
    ∃ z : T.positive n, T.projection n z = centre T V β hβ ∧
      (∀ w : T.positive n, T.projection n w = centre T V β hβ → w = z) ∧
      IsDiscreteValuationRing ((T.positive n).presheaf.stalk z) := by
  let y := classifyFullLevel β (closedPoint K)
  have : IsIntegral (componentPrimitive K N T.tame T.fine y p n) :=
    componentPrimitive_integral K N T.tame T.fine p V hss β n
  obtain ⟨_, _, z, hz, huniq, hDVR, _⟩ :=
    IgusaComponentBranch.unique_branch K N T.tame T.fine p V hss β n
  have H := transport_component_unique_DVR T.tame T.fine T.point y hβ n z hz huniq hDVR
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)

include hss in
/-- Every supersingular point of the selected tame component has exactly one
point above it on the actual proper positive-level cover. -/
theorem lemma71_supersingular_unique (n : ℕ) :
    ∃! z : Z[n], (q[n]) z = j (centre T V β hβ) := by
  obtain ⟨w, hw, huniq, hDVR⟩ := supersingular_affine_unique_regular T V hss β hβ n
  have : IsRegularLocalRing ((T.positive n).presheaf.stalk w) := inferInstance
  have : IsFinite (T.projection n) := (componentPrimitive_finite_flat K N T.tame T.fine T.point p n).1
  have : LocallyOfFiniteType T.baseMap := (component_finiteType_quasiSeparated K N T.tame T.fine T.point).1
  have : LocallyOfFiniteType (T.projection n ≫ T.baseMap) := inferInstance
  have : IsNoetherian B := isNoetherian_of_finiteType r
  exact coverNormalization_existsUnique_fibre (T.projection n ≫ T.baseMap) (T.projection n)
    j (centre T V β hβ) w hw huniq

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem centre_closed :
    IsClosed {j (centre T V β hβ)} := by
  let y := centre T V β hβ
  let t := IsOpenImmersion.lift T.inclusion (classifyFullLevel β) (by
    rintro _ ⟨z, rfl⟩
    have hz : z = closedPoint K := Subsingleton.elim _ _
    rw [hz]
    exact ⟨y, rfl⟩)
  have ht : t ≫ T.inclusion = classifyFullLevel β := IsOpenImmersion.lift_fac _ _ _
  have hs : (t ≫ j) ≫ r = 𝟙 (Spec (.of K)) := by
    rw [Category.assoc, (tameCompactification T).obj.ι_π, ← Category.assoc, ht]
    exact classifyFullLevel_comp_structure T.tame T.fine β
  have hy : t (closedPoint K) = y :=
    Subtype.ext (congrArg (fun g : Spec (.of K) ⟶ fullLevelScheme K N ↦ g (closedPoint K)) ht)
  have hPoint : (t ≫ j) (closedPoint K) = j y := congrArg j hy
  exact hPoint ▸ isClosed_singleton_of_section hs

include hss in
/-- The unique point above each supersingular geometric point is totally ramified. -/
theorem lemma71_supersingular_totallyRamified (n : ℕ) :
    let _ := properPrimitiveCover_regular K N T.tame T.fine p
      T.model.equation T.model.supersingular T.marking n
    let _ := (q[n]).functionFieldMap.hom.toAlgebra
    ∃ z : CodimensionOnePoint Z[n], (q[n]) z = j (centre T V β hβ) ∧
      ((Z[n]).toPlace (k := K) (z : Z[n])).IsTotallyRamified (B).functionField := by
  dsimp only
  have : IsRegular Z[n] := properPrimitiveCover_regular K N T.tame T.fine p
    T.model.equation T.model.supersingular T.marking n
  have : IsFinite q[n] := (lemma71_absolute_degree T n).1
  have : SmoothOfRelativeDimension 1 r := componentCompactification_smooth K N T.tame T.fine T.point
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 _
  have : IsRegular B := IsRegular.of_smooth r
  have : (B).IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstanceAs (IsProper r),
    topologicalKrullDim_eq_of_smoothOfRelativeDimension r⟩
  have hZ : SmoothOfRelativeDimension 1 (q[n] ≫ r) := properPrimitiveCover_smooth K N T.tame T.fine p
    T.model.equation T.model.supersingular T.marking n
  have : (Z[n]).IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨inferInstance,
    properPrimitiveCover_proper K N T.tame T.fine p T.model.equation T.model.supersingular T.marking n,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (q[n] ≫ r)⟩
  obtain ⟨w, hw, huniq⟩ := lemma71_supersingular_unique T V hss β hβ n
  have hclosed : IsClosed {w} := by
    have he : (q[n] : Z[n] → B) ⁻¹' {j (centre T V β hβ)} = {w} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hw, huniq⟩
    rw [← he]
    exact (centre_closed T V β hβ).preimage (q[n]).continuous
  let z : CodimensionOnePoint Z[n] :=
    ⟨w, coheight_eq_of_isClosed_of_smoothOfRelativeDimension (q[n] ≫ r) hclosed⟩
  exact ⟨z, hw, IgusaUniquePlace.isTotallyRamified_toPlace_of_unique_fibre K (q[n]) z
    (fun z' hz' ↦ huniq z' (hz'.trans hw))⟩

private theorem properOneVariable (m : ℕ) : IsFunctionField K (Z[m]).functionField := by
  have : SmoothOfRelativeDimension 1 (q[m] ≫ r) := properPrimitiveCover_smooth K N T.tame T.fine p
    T.model.equation T.model.supersingular T.marking m
  have : (Z[m]).IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨inferInstance,
    properPrimitiveCover_proper K N T.tame T.fine p T.model.equation T.model.supersingular T.marking m,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (q[m] ≫ r)⟩
  exact Scheme.IsCurveOver.isFunctionField

private theorem properStep_projection_comp (m : ℕ) : s[m] ≫ q[m] = q[m + 1] := by
  have H := properPrimitiveForget_comp K N T.tame T.fine p T.model.equation
    T.model.supersingular T.marking m
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)

local instance (m : ℕ) : (s[m]).IsOver (Spec (.of K)) := ⟨
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (properStep_projection_comp T m))⟩

private abbrev markedY : fullLevelScheme K N := classifyFullLevel β (closedPoint K)
private abbrev localRingAtLevel (m : ℕ) :=
  IgusaComponentTower.B K N T.tame T.fine (markedY V β) p m

private abbrev localChartAtLevel (m : ℕ) :
    Spec (localRingAtLevel T V β m) ⟶ T.positive m :=
  IgusaComponentTower.j K N T.tame T.fine (markedY V β) p m ≫
    (componentPrimitiveTransportIso K N T.tame T.fine p hβ m).inv

private instance localChartAtLevel_dominant (m : ℕ) :
    IsDominant (localChartAtLevel T V β hβ m) := by
  let _ := IgusaComponentTower.j_dominant K N T.tame T.fine (markedY V β) p m
  dsimp only [localChartAtLevel]
  infer_instance

private instance localChartAtLevel_preimmersion (m : ℕ) :
    IsPreimmersion (localChartAtLevel T V β hβ m) := by
  let _ := IgusaComponentTower.j_preimmersion K N T.tame T.fine (markedY V β) p m
  dsimp only [localChartAtLevel]
  infer_instance

private theorem transport_point_image {X X' Y : Scheme.{u}} (e : X ≅ X')
    (f : X → Y) (f' : X' → Y) (h : ∀ x, f' (e.hom x) = f x)
    (z : X') : f (e.inv z) = f' z := by
  have he : e.hom (e.inv z) = z := congrArg (fun t : X' ⟶ X' ↦ t z) e.inv_hom_id
  exact ((h (e.inv z)).symm.trans (congrArg f' he))

omit [IsAlgClosed K] in
private theorem transport_component_chart_center
    (hN : (N : K) ≠ 0) (h3 : 3 ≤ N) (x y : fullLevelScheme K N)
    (hy : y ∈ componentOpen K N hN h3 x) (n : ℕ)
    {R : CommRingCat.{u}} [IsLocalRing R]
    (l : Spec R ⟶ componentPrimitive K N hN h3 y p n)
    (hl : componentInclusion K N hN h3 y
      (componentPrimitiveMap K N hN h3 y p n (l (closedPoint R))) = y) :
    componentPrimitiveMap K N hN h3 x p n
      ((l ≫ (componentPrimitiveTransportIso K N hN h3 p hy n).inv) (closedPoint R)) = ⟨y, hy⟩ := by
  let e := componentPrimitiveTransportIso K N hN h3 p hy n
  let f (z : componentPrimitive K N hN h3 x p n) :=
    componentInclusion K N hN h3 x (componentPrimitiveMap K N hN h3 x p n z)
  let f' (z : componentPrimitive K N hN h3 y p n) :=
    componentInclusion K N hN h3 y (componentPrimitiveMap K N hN h3 y p n z)
  have h := transport_point_image (Y := fullLevelScheme K N) e f f'
    (componentPrimitiveTransportIso_apply_base K N hN h3 p hy n) (l (closedPoint R))
  exact (congrArg (componentPrimitiveMap K N hN h3 x p n) (Scheme.Hom.comp_apply l e.inv _)).trans
    (Subtype.ext (h.trans hl))

private theorem localChartAtLevel_center (m : ℕ)
    [IsLocalRing (localRingAtLevel T V β m)] :
    T.projection m (localChartAtLevel T V β hβ m (closedPoint (localRingAtLevel T V β m))) =
      centre T V β hβ := by
  let y := markedY V β
  let l := IgusaComponentTower.j K N T.tame T.fine y p m
  have H := transport_component_chart_center T.tame T.fine T.point y hβ m l
    (IgusaComponentTower.j_center K N T.tame T.fine y p m)
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)

private theorem transport_chart_comm {X X' Y Y' S'' S' : Scheme.{u}}
    (e : Y ≅ Y') (e' : X ≅ X') (v : X' ⟶ Y') (t : X ⟶ Y)
    (l : S' ⟶ Y') (l' : S'' ⟶ X') (a : S'' ⟶ S')
    (hv : l' ≫ v = a ≫ l) (hc : e'.hom ≫ v = t ≫ e.hom) :
    (l' ≫ e'.inv) ≫ t = a ≫ l ≫ e.inv := by
  have hinv : e'.inv ≫ t = v ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, ← hc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Category.assoc, hinv, ← Category.assoc, hv, Category.assoc]

include hss in
/-- The different of the actual proper transition at a supersingular point of
the fixed tame component is ((p-1)p^{2(n+2)-2}), where the upper exponent is (n+2). -/
theorem lemma71_step_different (n : ℕ) :
    HasMarkedRelativePlace K s[n] q[n] (j (centre T V β hβ)) ((p - 1) * p ^ (2 * (n + 2) - 2)) := by
  let y := markedY V β
  let h := componentChar K N T.tame T.fine y p
  let E := (componentFamily K N T.tame T.fine y).curve
  let R := localRingAtLevel T V β n
  let A := localRingAtLevel T V β (n + 1)
  let a : R ⟶ A := by
    have H := (IgusaPrimitiveChart.primitiveForget (IgusaComponentBranch.family K N T.tame T.fine y) p
      (IgusaComponentBranch.charLocal K N T.tame T.fine y p) n).appTop
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)
  let l := IgusaComponentTower.j K N T.tame T.fine y p n
  let l' := IgusaComponentTower.j K N T.tame T.fine y p (n + 1)
  let e := componentPrimitiveTransportIso K N T.tame T.fine p hβ n
  let e' := componentPrimitiveTransportIso K N T.tame T.fine p hβ (n + 1)
  let v := IgusaPrimitiveChart.primitiveForget E p h n
  have hv : l' ≫ v = Spec.map a ≫ l := by
    have H := IgusaComponentTower.j_forget K N T.tame T.fine y p n
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)
  have hc : e'.hom ≫ v = T.forget n ≫ e.hom := by
    have H := componentPrimitiveTransportIso_forget K N T.tame T.fine p hβ n
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)
  have ha : localChartAtLevel T V β hβ (n + 1) ≫ T.forget n =
      Spec.map a ≫ localChartAtLevel T V β hβ n := by
    have H := transport_chart_comm e e' v (T.forget n) l l' (Spec.map a) hv hc
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)
  let d := (p - 1) * p ^ (n + 1) * p ^ (n + 1)
  have hd : let _ : Algebra R A := a.hom.toAlgebra
      DvrDifferent R A d := by
    have H := (IgusaComponentBranch.wild_different K N T.tame T.fine p V hss β n).unpack
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)
  have : IsNoetherian B := isNoetherian_of_finiteType r
  have : LocallyOfFiniteType T.baseMap := (component_finiteType_quasiSeparated K N T.tame T.fine T.point).1
  have : IsFinite (T.projection n) := (componentPrimitive_finite_flat K N T.tame T.fine T.point p n).1
  have : IsFinite (T.projection (n + 1)) := (componentPrimitive_finite_flat K N T.tame T.fine T.point p (n + 1)).1
  have : IsFinite (T.forget n) := by
    have H := (IgusaPrimitiveChart.primitiveForget_finite_flat_degree
      (componentFamily K N T.tame T.fine T.point).curve p (componentChar K N T.tame T.fine T.point p) n).1
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `H)
  have hUniq (z z' : Z[n]) (hz : q[n] z = j (centre T V β hβ))
      (hz' : q[n] z' = j (centre T V β hβ)) : z = z' := by
    obtain ⟨_, _, h⟩ := lemma71_supersingular_unique T V hss β hβ n
    exact (h z hz).trans (h z' hz').symm
  let _ : Algebra R A := a.hom.toAlgebra
  have Hcert : DvrDifferent R A d := hd
  let _ := Hcert.lowerDomain
  let _ := Hcert.upperDomain
  let _ := Hcert.lowerDvr
  let _ := Hcert.upperDvr
  have hB := localChartAtLevel_center T V β hβ n
  have hA := localChartAtLevel_center T V β hβ (n + 1)
  let mA := T.projection (n + 1) ≫ T.baseMap
  let mB := T.projection n ≫ T.baseMap
  have hftA : LocallyOfFiniteType mA := inferInstanceAs (LocallyOfFiniteType (T.projection (n + 1) ≫ T.baseMap))
  have hftB : LocallyOfFiniteType mB := inferInstanceAs (LocallyOfFiniteType (T.projection n ≫ T.baseMap))
  let lB := localChartAtLevel T V β hβ n
  let lA := localChartAtLevel T V β hβ (n + 1)
  have th := @coverNormalizationMapOf_markedRelativePlace K _ _ (T.positive (n + 1)) (T.positive n) T.base B
    inferInstance inferInstance inferInstance (T.projection (n + 1)) (T.projection n) j
    (T.forget n) inferInstance (T.forget_projection n) inferInstance inferInstance inferInstance inferInstance
    mA hftA mB hftB r R A lB (localChartAtLevel_dominant T V β hβ n)
    (localChartAtLevel_preimmersion T V β hβ n) lA
    (localChartAtLevel_dominant T V β hβ (n + 1))
    (localChartAtLevel_preimmersion T V β hβ (n + 1)) a ha d
  have fA := properOneVariable T (n + 1)
  have fB := properOneVariable T n
  have hresult := th hd (by
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `fA)) (by
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `fB))
    (centre T V β hβ) hB hA (by
    run_tac Lean.Elab.Tactic.withMainContext do
      (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `hUniq))
  have hnum : (p - 1) * p ^ (2 * (n + 2) - 2) = d := by
    dsimp only [d]
    rw [show 2 * (n + 2) - 2 = (n + 1) + (n + 1) by omega, pow_add, Nat.mul_assoc]
  rw [hnum]
  run_tac Lean.Elab.Tactic.withMainContext do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getFVarFromUserName `hresult)

end Centre

#print axioms lemma71_supersingular_unique
#print axioms lemma71_supersingular_totallyRamified
#print axioms lemma71_step_different

end
end Paper63
