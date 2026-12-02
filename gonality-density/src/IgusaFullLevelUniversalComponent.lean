import IgusaFullLevelUniversalCompletion
import IgusaGeneratorWitness
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk

/-!
# Integral primitive covers on a full-level component

An open-and-closed connected component through a marked supersingular point is an
integral affine curve. The completed stalk factors through that component and
dominates it. The primitive Igusa divisor is integral at every level by descent
from the actual completed-stalk chart.
-/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaPrincipalMass IgusaPrimitiveChart IgusaHasseLocal IgusaOrdinaryScheme IsLocalRing

namespace IgusaFullLevelUniversal

noncomputable section

universe u

variable (K : Type u) [Field K] (N : ℕ) [NeZero N]
  (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)

private abbrev Y := fullLevelScheme K N
private abbrev m : Y K N ⟶ Spec (.of K) := (fullLevelSchemeOver K N hN hlevel).hom

include hN hlevel in
private theorem levelSmooth : Smooth (m K N hN hlevel) := by
  have : SmoothOfRelativeDimension 1 (m K N hN hlevel) := fullLevelScheme_smooth K N hN hlevel
  exact SmoothOfRelativeDimension.smooth 1 _

include hN hlevel in
private theorem levelLocallyNoetherian : IsLocallyNoetherian (Y K N) := by
  have : Smooth (m K N hN hlevel) := levelSmooth K N hN hlevel
  exact LocallyOfFiniteType.isLocallyNoetherian (m K N hN hlevel)

/-- The connected component of the smooth full-level scheme through the chosen point. -/
def componentOpen (x : Y K N) : (Y K N).Opens := by
  have : IsLocallyNoetherian (Y K N) := levelLocallyNoetherian K N hN hlevel
  have : LocallyConnectedSpace (Y K N) := locallyConnectedSpace_of_isLocallyNoetherian _
  exact (Y K N).connectedComponentOpen x

abbrev component (x : Y K N) := (componentOpen K N hN hlevel x).toScheme

abbrev componentInclusion (x : Y K N) :
    component K N hN hlevel x ⟶ Y K N :=
  (componentOpen K N hN hlevel x).ι

instance componentInclusion_open (x : Y K N) :
    IsOpenImmersion (componentInclusion K N hN hlevel x) :=
  inferInstanceAs (IsOpenImmersion (componentOpen K N hN hlevel x).ι)

@[simp]
theorem componentOpen_coe (x : Y K N) :
    (componentOpen K N hN hlevel x : Set (Y K N)) = connectedComponent x :=
  rfl

instance componentInclusion_closed (x : Y K N) :
    IsClosedImmersion (componentInclusion K N hN hlevel x) := by
  have : IsLocallyNoetherian (Y K N) := levelLocallyNoetherian K N hN hlevel
  have : LocallyConnectedSpace (Y K N) := locallyConnectedSpace_of_isLocallyNoetherian _
  exact inferInstanceAs (IsClosedImmersion ((Y K N).connectedComponentOpen x).ι)

instance component_affine (x : Y K N) : IsAffine (component K N hN hlevel x) :=
  isAffine_of_isAffineHom (componentInclusion K N hN hlevel x)

theorem component_smooth (x : Y K N) :
    SmoothOfRelativeDimension 1 (componentInclusion K N hN hlevel x ≫ m K N hN hlevel) := by
  let j := componentInclusion K N hN hlevel x
  have : IsOpenImmersion j := inferInstance
  have : SmoothOfRelativeDimension 0 j := inferInstance
  have : SmoothOfRelativeDimension 1 (m K N hN hlevel) := fullLevelScheme_smooth K N hN hlevel
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ m K N hN hlevel))

instance component_integral (x : Y K N) : IsIntegral (component K N hN hlevel x) := by
  have : IsLocallyNoetherian (Y K N) := levelLocallyNoetherian K N hN hlevel
  have : LocallyConnectedSpace (Y K N) := locallyConnectedSpace_of_isLocallyNoetherian _
  have : ConnectedSpace (component K N hN hlevel x) :=
    inferInstanceAs (ConnectedSpace ((Y K N).connectedComponentOpen x).toScheme)
  let f := componentInclusion K N hN hlevel x ≫ m K N hN hlevel
  have : SmoothOfRelativeDimension 1 f := component_smooth K N hN hlevel x
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := isRegularLocalRing_stalk_of_smooth f
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk _

/-- The structure map of the affine component is of finite type and quasi-separated. -/
theorem component_finiteType_quasiSeparated (x : Y K N) :
    LocallyOfFiniteType (componentInclusion K N hN hlevel x ≫ m K N hN hlevel) ∧
      QuasiCompact (componentInclusion K N hN hlevel x ≫ m K N hN hlevel) ∧
      QuasiSeparated (componentInclusion K N hN hlevel x ≫ m K N hN hlevel) := by
  let f := componentInclusion K N hN hlevel x ≫ m K N hN hlevel
  have : SmoothOfRelativeDimension 1 f := component_smooth K N hN hlevel x
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsAffineHom f := isAffineHom_of_isAffine _
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable (x : Y K N)

private abbrev A := (Y K N).presheaf.stalk x
private abbrev B := AdicCompletion (maximalIdeal (A K N x)) (A K N x)
private abbrev completedMap : Spec (.of (B K N x)) ⟶ Y K N :=
  Spec.map (CommRingCat.ofHom (algebraMap (A K N x) (B K N x))) ≫ (Y K N).fromSpecStalk x

private theorem inComponent : x ∈ componentOpen K N hN hlevel x := by
  change x ∈ (componentOpen K N hN hlevel x : Set (Y K N))
  rw [componentOpen_coe]
  exact mem_connectedComponent

/-- The canonical completed-stalk map factors through the component of its closed point. -/
def completedComponentMap :
    Spec (.of (B K N x)) ⟶ component K N hN hlevel x :=
  Spec.map (CommRingCat.ofHom (algebraMap (A K N x) (B K N x))) ≫
    (componentOpen K N hN hlevel x).fromSpecStalkOfMem x (inComponent K N hN hlevel x)

@[reassoc]
theorem completedComponentMap_inclusion :
    completedComponentMap K N hN hlevel x ≫ componentInclusion K N hN hlevel x =
      completedMap K N x := by
  unfold completedComponentMap
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]

private theorem completedMapToOpen_dominant {S : Scheme.{u}} (U : S.Opens) {z : S}
    (hz : z ∈ U) [IsIntegral U.toScheme] [IsNoetherianRing (S.presheaf.stalk z)] :
    let R := S.presheaf.stalk z
    let C := AdicCompletion (maximalIdeal R) R
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ U.fromSpecStalkOfMem z hz) := by
  let R := S.presheaf.stalk z
  let C := AdicCompletion (maximalIdeal R) R
  let z' : U.toScheme := ⟨z, hz⟩
  have hiso : IsIso (U.ι.stalkMap z') := (IsOpenImmersion.iff_isIso_stalkMap.mp
    (inferInstanceAs (IsOpenImmersion U.ι))).2 z'
  let e := (@asIso _ _ _ _ (U.ι.stalkMap z') hiso).symm
  let i : U.toScheme.presheaf.stalk z' ⟶ R := e.hom
  let a : R ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap R C)
  let q := i ≫ a
  have hi : Function.Injective i := e.commRingCatIsoToRingEquiv.injective
  have ha : Function.Injective a := AdicCompletion.of_injective (maximalIdeal R) R
  have hq : IsDominant (Spec.map q) :=
    ⟨RingHom.denseRange_comap_of_injective q.hom (ha.comp hi)⟩
  let f := U.toScheme.fromSpecStalk z'
  have hf : IsDominant f := IgusaIntegralCover.stalk_dominant _ _
  have hcomp : IsDominant (Spec.map q ≫ f) :=
    ⟨hf.denseRange.comp hq.denseRange f.continuous⟩
  rw [Spec.map_comp, Category.assoc] at hcomp
  dsimp only [Scheme.Opens.fromSpecStalkOfMem]
  exact hcomp

instance completedComponentMap_dominant :
    IsDominant (completedComponentMap K N hN hlevel x) := by
  have : IsLocallyNoetherian (Y K N) := levelLocallyNoetherian K N hN hlevel
  have : IsNoetherianRing ((Y K N).presheaf.stalk x) := inferInstance
  exact completedMapToOpen_dominant (componentOpen K N hN hlevel x)
    (inComponent K N hN hlevel x)

instance completedComponentMap_quasiCompact :
    QuasiCompact (completedComponentMap K N hN hlevel x) := by
  have : IsAffineHom (completedComponentMap K N hN hlevel x) := isAffineHom_of_isAffine _
  infer_instance

/-- The marked elliptic family restricted to this full-level component. -/
abbrev componentFamily : EllObj (Spec (.of K)) :=
  (universalFamily K N hN hlevel).baseChangeFunctor.obj
    (Over.mk (componentInclusion K N hN hlevel x))

private abbrev componentFamilyProjection :
    componentFamily K N hN hlevel x ⟶ universalFamily K N hN hlevel :=
  (universalFamily K N hN hlevel).baseChangeFunctorHom
    (Over.mk (componentInclusion K N hN hlevel x))

variable (p : ℕ) [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
/-- The characteristic-p relation for the full-level connected component. -/
theorem componentChar :
    (p : Γ(component K N hN hlevel x, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom (componentFamily K N hN hlevel x).structureMap
    (Scheme.natCast_spec_eq_zero (p := p) (.of K))

/-- The primitive Igusa cover over the selected integral component. -/
abbrev componentPrimitive (n : ℕ) : Scheme.{u} :=
  (IgusaPrimitiveDivisor.primitiveIdeal (componentFamily K N hN hlevel x).curve
    p (componentChar K N hN hlevel x p) n).subscheme

abbrev componentPrimitiveMap (n : ℕ) :
    componentPrimitive K N hN hlevel x p n ⟶ component K N hN hlevel x :=
  IgusaPrimitiveDivisor.structureMap (componentFamily K N hN hlevel x).curve
    p (componentChar K N hN hlevel x p) n

theorem componentPrimitive_finite_flat (n : ℕ) :
    IsFinite (componentPrimitiveMap K N hN hlevel x p n) ∧
      Flat (componentPrimitiveMap K N hN hlevel x p n) :=
  IgusaPrimitiveDivisor.finite_flat _ _ _ _

theorem componentPrimitive_finrank (n : ℕ) (s : component K N hN hlevel x) :
    (componentPrimitiveMap K N hN hlevel x p n).finrank s = (p ^ (n + 1)).totient :=
  IgusaPrimitiveDivisor.finrank _ _ _ _ _

variable [IsAlgClosed K]

/-- A single pointed Weierstrass pullback at a marked supersingular point gives all the
ramified primitive charts on the full-level component. -/
theorem component_completed_charts
    (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
      (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom))) :
    let x := (classifyFullLevel β) (closedPoint K)
    let g := completedComponentMap K N hN hlevel x
    let _ : CharP (B K N x) p := fullLevelCompletedStalk_charP p hN hlevel (classifyFullLevel β)
      (classifyFullLevel_comp_structure hN hlevel β)
    ∃ (W : WeierstrassCurve (B K N x)) (hW : W.IsElliptic),
      let _ : W.IsElliptic := hW
      ∃ _ : FamilyPullback W.toEllipticCurveGeom (componentFamily K N hN hlevel x).curve g,
        Irreducible (hasseCoeff p W) ∧ ∀ n : ℕ, HasRamifiedResidualChart p W
          (Scheme.natCast_eq_zero_of_hom g (componentChar K N hN hlevel x p)) n := by
  let x := (classifyFullLevel β) (closedPoint K)
  let g := completedComponentMap K N hN hlevel x
  let _ : CharP (B K N x) p := fullLevelCompletedStalk_charP p hN hlevel (classifyFullLevel β)
    (classifyFullLevel_comp_structure hN hlevel β)
  obtain ⟨W, hW, α, hα, hHasse, _, hchart⟩ :=
    exists_totally_ramified_chart_at_supersingular_point p hN hlevel V hss β
  let : W.IsElliptic := hW
  let e := (existsUnique_universalFamily K N hN hlevel α).exists.choose
  have he : e.base = completedMap K N x :=
    (existsUnique_universalFamily K N hN hlevel α).exists.choose_spec.1.trans hα
  let j := componentFamilyProjection K N hN hlevel x
  let f := EllObj.Hom.lift j e g ((completedComponentMap_inclusion K N hN hlevel x).trans he.symm)
  let P : FamilyPullback W.toEllipticCurveGeom (componentFamily K N hN hlevel x).curve g :=
    ⟨f.total, f.isPullback, f.zero_total⟩
  exact ⟨W, hW, P, hHasse, hchart⟩

/-- At every level the actual primitive Igusa cover of the component through a marked
supersingular point is integral and its generator open is nonempty. -/
theorem componentPrimitive_integral_and_generatorNonempty
    (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
      (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom))) (n : ℕ) :
    let x := (classifyFullLevel β) (closedPoint K)
    IsIntegral (componentPrimitive K N hN hlevel x p n) ∧
      Nonempty (generators (componentFamily K N hN hlevel x).curve p
        (componentChar K N hN hlevel x p) n) := by
  let x := (classifyFullLevel β) (closedPoint K)
  let g := completedComponentMap K N hN hlevel x
  let _ : CharP (B K N x) p := fullLevelCompletedStalk_charP p hN hlevel (classifyFullLevel β)
    (classifyFullLevel_comp_structure hN hlevel β)
  obtain ⟨W, hW, P, hHasse, hchart⟩ := component_completed_charts K N hN hlevel p V hss β
  let : W.IsElliptic := hW
  have hred : IsReduced (componentFamily K N hN hlevel x).base :=
    inferInstanceAs (IsReduced (component K N hN hlevel x))
  have hdom : IsDominant g := completedComponentMap_dominant K N hN hlevel x
  have hqc : QuasiCompact g := completedComponentMap_quasiCompact K N hN hlevel x
  refine ⟨@IgusaIntegralCover.integral_of_chart _ (componentFamily K N hN hlevel x).curve p _
    (componentChar K N hN hlevel x p) hred _ _ _ g hdom hqc W hW P n (hchart n), ?_⟩
  have : IsLocallyNoetherian (Y K N) := levelLocallyNoetherian K N hN hlevel
  have : IsNoetherianRing (A K N x) :=
    inferInstanceAs (IsNoetherianRing ((Y K N).presheaf.stalk x))
  have : IsAdicComplete (maximalIdeal (B K N x)) (B K N x) := inferInstance
  obtain ⟨hDom, hDVR⟩ := fullLevelCompletedStalk_isDiscreteValuationRing hN hlevel
    (classifyFullLevel β) (classifyFullLevel_comp_structure hN hlevel β)
  let k := fullLevelCompletedStalk_residueFieldRingEquiv hN hlevel
    (classifyFullLevel β) (classifyFullLevel_comp_structure hN hlevel β)
  let : CharP (ResidueField (B K N x)) p :=
    charP_of_injective_ringHom (f := k.symm.toRingHom) k.symm.injective p
  have hres : (W.map (residue (B K N x))).IsSupersingular p := by
    apply (WeierstrassCurve.isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero
      (W := W.map (residue (B K N x)))).mpr
    change hasseCoeff p (W.map (residue (B K N x))) = 0
    rw [hasseCoeff_map, residue_eq_zero_iff, mem_maximalIdeal]
    exact hHasse.not_isUnit
  exact IgusaGeneratorWitness.nonempty_of_transverse (componentFamily K N hN hlevel x).curve p
    (componentChar K N hN hlevel x p) g W P hres hHasse n

theorem componentPrimitive_integral
    (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
      (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom))) (n : ℕ) :
    IsIntegral (componentPrimitive K N hN hlevel ((classifyFullLevel β) (closedPoint K)) p n) :=
  (componentPrimitive_integral_and_generatorNonempty K N hN hlevel p V hss β n).1

theorem componentPrimitive_generatorNonempty
    (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
      (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom))) (n : ℕ) :
    let x := (classifyFullLevel β) (closedPoint K)
    Nonempty (generators (componentFamily K N hN hlevel x).curve p
      (componentChar K N hN hlevel x p) n) :=
  (componentPrimitive_integral_and_generatorNonempty K N hN hlevel p V hss β n).2

#print axioms component_integral
#print axioms completedComponentMap_dominant
#print axioms component_completed_charts
#print axioms componentPrimitive_integral
#print axioms componentPrimitive_generatorNonempty

end

end IgusaFullLevelUniversal
