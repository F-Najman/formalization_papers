import IgusaFullLevelUniversalNormalizationFibre
import IgusaFullLevelUniversalNormalizationField
import IgusaComponentBranch

/-!
# The actual proper Igusa cover of the marked full-level component
-/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaPrincipalMass IsLocalRing

namespace IgusaFullLevelUniversal

noncomputable section

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]
  (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) (p : ℕ) [Fact p.Prime] [CharP K p]
  (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom))) (n : ℕ)

local notation "x" => (classifyFullLevel β) (closedPoint K)
local notation "A" => component K N hN hlevel x
local notation "X" => componentPrimitive K N hN hlevel x p n
local notation "f" => componentPrimitiveMap K N hN hlevel x p n
local notation "C" => componentCompactification K N hN hlevel x

omit [IsAlgClosed K] in
private theorem properBase_qs : QuasiSeparatedSpace (C).Xbar := by
  have : IsNoetherian (C).Xbar := isNoetherian_of_finiteType (C).p
  infer_instance

/-- The unique point of the selected component lying over its marked point. -/
def markedComponentPoint : A :=
  ⟨x, by
    change x ∈ (componentOpen K N hN hlevel x : Set (fullLevelScheme K N))
    rw [componentOpen_coe]
    exact mem_connectedComponent⟩

include hss in
/-- The normalization of the proper full-level component in the actual primitive Igusa
function field. -/
abbrev properPrimitiveCover : Scheme.{u} :=
  let := componentPrimitive_integral K N hN hlevel p V hss β n
  let := properBase_qs K N hN hlevel V β
  coverNormalization f (C).j

include hss in
/-- The map of the normalized Igusa cover to the proper full-level component. -/
abbrev properPrimitiveCoverMap :
    properPrimitiveCover K N hN hlevel p V hss β n ⟶ (C).Xbar :=
  let := componentPrimitive_integral K N hN hlevel p V hss β n
  let := properBase_qs K N hN hlevel V β
  coverNormalizationMap f (C).j

theorem properPrimitiveCover_finite :
    IsFinite (properPrimitiveCoverMap K N hN hlevel p V hss β n) := by
  have : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β n
  have : QuasiSeparatedSpace (C).Xbar := properBase_qs K N hN hlevel V β
  obtain ⟨hf, hflat⟩ := componentPrimitive_finite_flat K N hN hlevel x p n
  have : Surjective f := IgusaPrimitiveDivisor.surjective _ _ _ _
  exact coverNormalization_finite f (C).j (C).p

theorem properPrimitiveCover_dominant :
    IsDominant (properPrimitiveCoverMap K N hN hlevel p V hss β n) := by
  have : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β n
  have : QuasiSeparatedSpace (C).Xbar := properBase_qs K N hN hlevel V β
  have : Surjective f := IgusaPrimitiveDivisor.surjective _ _ _ _
  exact inferInstanceAs (IsDominant (coverNormalizationMap f (C).j))

theorem properPrimitiveCover_regular :
    IsRegular (properPrimitiveCover K N hN hlevel p V hss β n) := by
  have : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β n
  have : QuasiSeparatedSpace (C).Xbar := properBase_qs K N hN hlevel V β
  obtain ⟨hf, hflat⟩ := componentPrimitive_finite_flat K N hN hlevel x p n
  have : Surjective f := IgusaPrimitiveDivisor.surjective _ _ _ _
  have : SmoothOfRelativeDimension 1 (C).p := componentCompactification_smooth K N hN hlevel x
  have hC := topologicalKrullDim_eq_of_smoothOfRelativeDimension (C).p (n := 1)
  exact coverNormalization_regular f (C).j (C).p (by simpa using hC.le)

theorem properPrimitiveCover_proper :
    IsProper (properPrimitiveCoverMap K N hN hlevel p V hss β n ≫ (C).p) := by
  have := properPrimitiveCover_finite K N hN hlevel p V hss β n
  infer_instance

theorem properPrimitiveCover_integral :
    IsIntegral (properPrimitiveCover K N hN hlevel p V hss β n) := by
  have : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β n
  have : QuasiSeparatedSpace (C).Xbar := properBase_qs K N hN hlevel V β
  have : Surjective f := IgusaPrimitiveDivisor.surjective _ _ _ _
  exact inferInstanceAs (IsIntegral (coverNormalization f (C).j))

theorem properPrimitiveCover_smooth :
    SmoothOfRelativeDimension 1
      (properPrimitiveCoverMap K N hN hlevel p V hss β n ≫ (C).p) := by
  have : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β n
  have : QuasiSeparatedSpace (C).Xbar := properBase_qs K N hN hlevel V β
  obtain ⟨hf, hflat⟩ := componentPrimitive_finite_flat K N hN hlevel x p n
  have : Surjective f := IgusaPrimitiveDivisor.surjective _ _ _ _
  have : SmoothOfRelativeDimension 1 (C).p := componentCompactification_smooth K N hN hlevel x
  have hC := topologicalKrullDim_eq_of_smoothOfRelativeDimension (C).p (n := 1)
  exact coverNormalization_smoothOfRelativeDimension f (C).j (C).p (by simpa using hC)

/-- The actual proper normalized Igusa cover has exactly one point over the marked
supersingular point. -/
theorem properPrimitiveCover_unique_branch :
    ∃! z : properPrimitiveCover K N hN hlevel p V hss β n,
      properPrimitiveCoverMap K N hN hlevel p V hss β n z =
        (C).j (markedComponentPoint K N hN hlevel V β) := by
  let y := markedComponentPoint K N hN hlevel V β
  obtain ⟨_, _, z, hz, huniq, hDVR, _⟩ :=
    IgusaComponentBranch.unique_branch K N hN hlevel p V hss β n
  have : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β n
  have : QuasiSeparatedSpace (C).Xbar := properBase_qs K N hN hlevel V β
  have : IsFinite f := (componentPrimitive_finite_flat K N hN hlevel x p n).1
  let m := (componentInclusion K N hN hlevel x) ≫ (fullLevelSchemeOver K N hN hlevel).hom
  have : LocallyOfFiniteType m := (component_finiteType_quasiSeparated K N hN hlevel x).1
  have : LocallyOfFiniteType (f ≫ m) := inferInstanceAs (LocallyOfFiniteType (f ≫ m))
  have hzy : f z = y := Subtype.ext hz
  have hunique (w : X) (hw : f w = y) : w = z :=
    huniq w (congrArg (componentInclusion K N hN hlevel x) hw)
  have : IsDiscreteValuationRing ((X).presheaf.stalk z) := hDVR
  have : IsRegularLocalRing ((X).presheaf.stalk z) := inferInstance
  exact coverNormalization_existsUnique_fibre (f ≫ m) f (C).j y z hzy hunique

private def markedComponentSection : Spec (.of K) ⟶ A :=
  IsOpenImmersion.lift (componentInclusion K N hN hlevel x) (classifyFullLevel β) (by
    rintro _ ⟨t, rfl⟩
    have ht : t = closedPoint K := Subsingleton.elim _ _
    rw [ht]
    exact ⟨markedComponentPoint K N hN hlevel V β, rfl⟩)

omit [IsAlgClosed K] in
private theorem markedComponentSection_inclusion :
    markedComponentSection K N hN hlevel V β ≫ componentInclusion K N hN hlevel x =
      classifyFullLevel β :=
  IsOpenImmersion.lift_fac _ _ _

omit [IsAlgClosed K] in
private theorem markedProperPoint_closed :
    IsClosed {(C).j (markedComponentPoint K N hN hlevel V β)} := by
  let t := markedComponentSection K N hN hlevel V β
  let s := t ≫ (C).j
  have ht := markedComponentSection_inclusion K N hN hlevel V β
  have hs : s ≫ (C).p = 𝟙 (Spec (.of K)) := by
    change (t ≫ (C).j) ≫ (C).p = _
    rw [Category.assoc, (C).obj.ι_π, ← Category.assoc, ht]
    exact classifyFullLevel_comp_structure hN hlevel β
  have hpoint : t (closedPoint K) = markedComponentPoint K N hN hlevel V β :=
    Subtype.ext (congrArg (fun (g : Spec (.of K) ⟶ fullLevelScheme K N) ↦ g (closedPoint K)) ht)
  have hspoint : s (closedPoint K) = (C).j (markedComponentPoint K N hN hlevel V β) :=
    congrArg (C).j hpoint
  exact hspoint ▸ isClosed_singleton_of_section hs

local notation "Z" => properPrimitiveCover K N hN hlevel p V hss β n
local notation "q" => properPrimitiveCoverMap K N hN hlevel p V hss β n

/-- The proper curve retains the actual primitive Igusa function field and the map
from the tame proper base field. -/
theorem properPrimitiveCover_functionFieldIso :
    let _ : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β n
    let _ : IsIntegral Z := properPrimitiveCover_integral K N hN hlevel p V hss β n
    let _ : IsDominant f := IgusaIntegralCover.dominant (componentFamily K N hN hlevel x).curve
      p (componentChar K N hN hlevel x p) n
    let _ : IsDominant (C).j := componentCompactification_dominant K N hN hlevel x
    let _ : IsDominant q := properPrimitiveCover_dominant K N hN hlevel p V hss β n
    ∃ e : (X).functionField ≅ (Z).functionField,
      (f ≫ (C).j).functionFieldMap ≫ e.hom = (q).functionFieldMap := by
  have : IsIntegral X := componentPrimitive_integral K N hN hlevel p V hss β n
  have : QuasiSeparatedSpace (C).Xbar := properBase_qs K N hN hlevel V β
  have : IsFinite f := (componentPrimitive_finite_flat K N hN hlevel x p n).1
  have : Surjective f := IgusaPrimitiveDivisor.surjective _ _ _ _
  let m := (componentInclusion K N hN hlevel x) ≫ (fullLevelSchemeOver K N hN hlevel).hom
  have : LocallyOfFiniteType m := (component_finiteType_quasiSeparated K N hN hlevel x).1
  have : LocallyOfFiniteType (f ≫ m) := inferInstanceAs (LocallyOfFiniteType (f ≫ m))
  exact coverNormalization_functionFieldIso (f ≫ m) f (C).j

/-- In the actual normalized proper Igusa cover, the place over the marked supersingular
point is totally ramified. -/
theorem properPrimitiveCover_totallyRamified :
    let _ : IsIntegral Z := properPrimitiveCover_integral K N hN hlevel p V hss β n
    let _ : IsRegular Z := properPrimitiveCover_regular K N hN hlevel p V hss β n
    let _ : (Z).Over (Spec (.of K)) := ⟨q ≫ (C).p⟩
    let _ : IsDominant q := properPrimitiveCover_dominant K N hN hlevel p V hss β n
    let _ : Algebra (C).Xbar.functionField (Z).functionField := (q).functionFieldMap.hom.toAlgebra
    ∃ z : CodimensionOnePoint Z, q z = (C).j (markedComponentPoint K N hN hlevel V β) ∧
      ((Z).toPlace (k := K) (z : Z)).IsTotallyRamified (C).Xbar.functionField := by
  dsimp only
  let Y := (C).Xbar
  let U := Z
  let g := q
  let m := (C).p
  let b := (C).j (markedComponentPoint K N hN hlevel V β)
  have : IsIntegral U := properPrimitiveCover_integral K N hN hlevel p V hss β n
  have : IsRegular U := properPrimitiveCover_regular K N hN hlevel p V hss β n
  have : IsFinite g := properPrimitiveCover_finite K N hN hlevel p V hss β n
  have : IsDominant g := properPrimitiveCover_dominant K N hN hlevel p V hss β n
  let : Algebra Y.functionField U.functionField := g.functionFieldMap.hom.toAlgebra
  let : Y.Over (Spec (.of K)) := ⟨m⟩
  let : U.Over (Spec (.of K)) := ⟨g ≫ m⟩
  let : g.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : SmoothOfRelativeDimension 1 m := componentCompactification_smooth K N hN hlevel x
  have : Smooth m := SmoothOfRelativeDimension.smooth 1 m
  have : IsRegular Y := IsRegular.of_smooth m
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper (C).p)
  have : Y.IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨inferInstance, ‹_›,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension m⟩
  have : SmoothOfRelativeDimension 1 (g ≫ m) :=
    properPrimitiveCover_smooth K N hN hlevel p V hss β n
  have : U.IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨inferInstance,
    properPrimitiveCover_proper K N hN hlevel p V hss β n,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (g ≫ m)⟩
  obtain ⟨w, hw, hwu⟩ := properPrimitiveCover_unique_branch K N hN hlevel p V hss β n
  have hclosed : IsClosed {w} := by
    have he : (g : U → Y) ⁻¹' {b} = {w} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hw, hwu⟩
    rw [← he]
    exact (markedProperPoint_closed K N hN hlevel V β).preimage g.continuous
  let z : CodimensionOnePoint U :=
    ⟨w, coheight_eq_of_isClosed_of_smoothOfRelativeDimension (g ≫ m) hclosed⟩
  exact ⟨z, hw, IgusaUniquePlace.isTotallyRamified_toPlace_of_unique_fibre K g z
    (fun z' hz' ↦ hwu z' (hz'.trans hw))⟩

#print axioms properPrimitiveCover_smooth
#print axioms properPrimitiveCover_unique_branch
#print axioms properPrimitiveCover_functionFieldIso
#print axioms properPrimitiveCover_totallyRamified

end

end IgusaFullLevelUniversal
