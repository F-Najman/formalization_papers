import IgusaUncompletedBranch
import IgusaComponentFields

/-! # The uncompleted branch on a modular component -/
open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaFullLevelUniversal IgusaPrincipalMass
namespace IgusaComponentBranch
noncomputable section
universe u

variable (K : Type u) [Field K] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
variable (x : fullLevelScheme K N)

theorem mem_component : x ∈ componentOpen K N hN hlevel x := by
  change x ∈ (componentOpen K N hN hlevel x : Set (fullLevelScheme K N))
  rw [componentOpen_coe]
  exact mem_connectedComponent

abbrev stalkBase := (fullLevelScheme K N).presheaf.stalk x

/-- Inclusion of the uncompleted modular local scheme in the connected component through x. -/
def localMap : Spec (stalkBase K N x) ⟶ component K N hN hlevel x :=
  (componentOpen K N hN hlevel x).fromSpecStalkOfMem x (mem_component K N hN hlevel x)

instance localMap_dominant : IsDominant (localMap K N hN hlevel x) := by
  let A := stalkBase K N x
  let c := Spec.map (CommRingCat.ofHom (algebraMap A (AdicCompletion (maximalIdeal A) A)))
  have : IsDominant (c ≫ localMap K N hN hlevel x) :=
    completedComponentMap_dominant K N hN hlevel x
  exact IsDominant.of_comp c _

instance localMap_preimmersion : IsPreimmersion (localMap K N hN hlevel x) := by
  let i := componentInclusion K N hN hlevel x
  have : IsPreimmersion (localMap K N hN hlevel x ≫ i) := by
    change IsPreimmersion ((componentOpen K N hN hlevel x).fromSpecStalkOfMem x _ ≫
      (componentOpen K N hN hlevel x).ι)
    rw [Scheme.Opens.fromSpecStalkOfMem_ι]
    infer_instance
  exact IsPreimmersion.of_comp _ i

instance localMap_qc : QuasiCompact (localMap K N hN hlevel x) := by
  have : IsAffineHom (localMap K N hN hlevel x) := isAffineHom_of_isAffine _
  infer_instance

abbrev family := (componentFamily K N hN hlevel x).curve.baseChange (localMap K N hN hlevel x)

variable (p : ℕ) [Fact p.Prime] [CharP K p]
abbrev charLocal := Scheme.natCast_eq_zero_of_hom (localMap K N hN hlevel x)
  (componentChar K N hN hlevel x p)

/-- Global sections of the primitive cover of the uncompleted modular local scheme. -/
abbrev branchRing (n : ℕ) := Γ((primitiveIdeal (family K N hN hlevel x) p (charLocal K N hN hlevel x p) n).subscheme,⊤)

variable [IsAlgClosed K] (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom)))

/-- At every marked supersingular point the actual integral cover has one point above it,
whose stalk is the full uncompleted primitive DVR. -/
theorem unique_branch (n : ℕ) :
    let x := classifyFullLevel β (closedPoint K)
    let X := componentPrimitive K N hN hlevel x p n
    let B := branchRing K N hN hlevel x p n
    letI := componentPrimitive_integral K N hN hlevel p V hss β n
    ∃ (_ : IsDomain B) (_ : IsDiscreteValuationRing B) (z : X),
      componentInclusion K N hN hlevel x (componentPrimitiveMap K N hN hlevel x p n z) = x ∧
      (∀ y : X, componentInclusion K N hN hlevel x (componentPrimitiveMap K N hN hlevel x p n y) = x → y = z) ∧
      IsDiscreteValuationRing (X.presheaf.stalk z) ∧ Nonempty (X.presheaf.stalk z ≃+* B) := by
  let x := classifyFullLevel β (closedPoint K)
  let A := stalkBase K N x
  let D := AdicCompletion (maximalIdeal A) A
  let g := localMap K N hN hlevel x
  let F := (componentFamily K N hN hlevel x).curve
  let E := family K N hN hlevel x
  let h := componentChar K N hN hlevel x p
  let hA := charLocal K N hN hlevel x p
  obtain ⟨hDom,hv⟩ := IgusaHasseLocal.fullLevelStalk_isDiscreteValuationRing hN hlevel
    (classifyFullLevel β) (classifyFullLevel_comp_structure hN hlevel β)
  have : IsDomain A := hDom
  have : IsDiscreteValuationRing A := hv
  let m : fullLevelScheme K N ⟶ Spec (.of K) := (fullLevelSchemeOver K N hN hlevel).hom
  have : SmoothOfRelativeDimension 1 m := fullLevelScheme_smooth K N hN hlevel
  have : Smooth m := SmoothOfRelativeDimension.smooth 1 m
  have : IsLocallyNoetherian (fullLevelScheme K N) := LocallyOfFiniteType.isLocallyNoetherian m
  have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing ((fullLevelScheme K N).presheaf.stalk x))
  have := IgusaHasseLocal.fullLevelCompletedStalk_isDiscreteValuationRing hN hlevel
    (classifyFullLevel β) (classifyFullLevel_comp_structure hN hlevel β)
  obtain ⟨hdD,hvD⟩ := this
  have : IsDomain D := hdD
  have : IsDiscreteValuationRing D := hvD
  have : Module.Flat A D := inferInstanceAs (Module.Flat A (AdicCompletion (maximalIdeal A) A))
  have : IsLocalHom (algebraMap A D) := inferInstanceAs (IsLocalHom (algebraMap A (AdicCompletion (maximalIdeal A) A)))
  have : Module.FaithfullyFlat A D := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let _ : CharP D p := IgusaHasseLocal.fullLevelCompletedStalk_charP p hN hlevel (classifyFullLevel β)
    (classifyFullLevel_comp_structure hN hlevel β)
  obtain ⟨W,hW,P,_,hc⟩ := component_completed_charts K N hN hlevel p V hss β
  let Q := FamilyPullback.canonical F g
  let P' : FamilyPullback W.toEllipticCurveGeom E (Spec.map (CommRingCat.ofHom (algebraMap A D))) :=
    IgusaStalkPlace.factorFamily P Q
  have : IsIntegral (primitiveIdeal F p h n).subscheme := componentPrimitive_integral K N hN hlevel p V hss β n
  have : IsReduced (componentFamily K N hN hlevel x).base := inferInstanceAs (IsReduced (component K N hN hlevel x))
  have hg1 : IsDominant g := localMap_dominant K N hN hlevel x
  have hg2 : QuasiCompact g := localMap_qc K N hN hlevel x
  have hg3 : IsPreimmersion g := localMap_preimmersion K N hN hlevel x
  obtain ⟨hb,hd,z,hz,hu,hr,he⟩ := @IgusaUncompletedBranch.branch A D _ hDom hv _ _ _ p _ _ E hA W hW _ F h g _ hg1 hg2 hg3 Q P' n _ (hc n)
  let i := componentInclusion K N hN hlevel x
  have hi : g ≫ i = (fullLevelScheme K N).fromSpecStalk x := Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  have hx : i (g (closedPoint A)) = x := (congrArg (fun m => m (closedPoint A)) hi).trans
    Scheme.fromSpecStalk_closedPoint
  exact ⟨hb,hd,z,(congrArg i hz).trans hx,fun y hy => hu y (i.injective (hy.trans hx.symm)),hr,he⟩

end
end IgusaComponentBranch
