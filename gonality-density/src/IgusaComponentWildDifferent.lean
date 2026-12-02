import IgusaComponentBranch
import IgusaChartActionSpecialize
import TauCeti.RingTheory.AdicCompletion.Flat.Basic

/-! # The wild different on the uncompleted modular branch -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaHasseLocal IgusaChartAction

namespace IgusaComponentBranch

noncomputable section

universe u

variable (K : Type u) [Field K] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
  (p : ℕ) [prime : Fact p.Prime] [CharP K p]

/-- Pullback of functions by the actual transition on the uncompleted branch. -/
abbrev wildTransitionAlgebra (x : fullLevelScheme K N) (n : ℕ) :
    Algebra (branchRing K N hN hlevel x p n) (branchRing K N hN hlevel x p (n + 1)) :=
  (primitiveForget (family K N hN hlevel x) p (charLocal K N hN hlevel x p) n).appTop.hom.toAlgebra

variable [IsAlgClosed K] (V : WeierstrassCurve K) [V.IsElliptic] (hss : V.IsSupersingular p)
  (β : (ModuliProblem.gamma (Spec (.of K)) N).obj
    (op (EllObj.mk (Spec (.of K)) (𝟙 _) V.toEllipticCurveGeom)))

include hss in
set_option maxHeartbeats 600000 in
/-- The different of the actual uncompleted wild step at a marked supersingular point. -/
theorem wild_different (n : ℕ) :
    let x := classifyFullLevel β (closedPoint K)
    PrimitiveForgetDifferent (A := stalkBase K N x) (family K N hN hlevel x) p
      (charLocal K N hN hlevel x p) n := by
  dsimp only
  let s := classifyFullLevel β
  let x := s (closedPoint K)
  let A : Type u := stalkBase K N x
  let D : Type u := AdicCompletion (maximalIdeal A) A
  let g := localMap K N hN hlevel x
  let F := (componentFamily K N hN hlevel x).curve
  let E := family K N hN hlevel x
  let hA := charLocal K N hN hlevel x p
  let m : fullLevelScheme K N ⟶ Spec (.of K) := (fullLevelSchemeOver K N hN hlevel).hom
  have sm : s ≫ m = 𝟙 _ := classifyFullLevel_comp_structure hN hlevel β
  have : SmoothOfRelativeDimension 1 m := fullLevelScheme_smooth K N hN hlevel
  have : Smooth m := SmoothOfRelativeDimension.smooth 1 m
  have : IsLocallyNoetherian (fullLevelScheme K N) := LocallyOfFiniteType.isLocallyNoetherian m
  have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing ((fullLevelScheme K N).presheaf.stalk x))
  obtain ⟨hDom, hVal⟩ := fullLevelStalk_isDiscreteValuationRing hN hlevel s sm
  let _ : IsDomain A := hDom
  let _ : IsDiscreteValuationRing A := hVal
  obtain ⟨hDomD, hValD⟩ := fullLevelCompletedStalk_isDiscreteValuationRing hN hlevel s sm
  let _ : IsDomain D := hDomD
  let _ : IsDiscreteValuationRing D := hValD
  let eD : ResidueField D ≃+* K := fullLevelCompletedStalk_residueFieldRingEquiv hN hlevel s sm
  let hpDres : CharP (ResidueField D) p :=
    charP_of_injective_ringHom (f := eD.symm.toRingHom) eD.symm.injective p
  let hpD : CharP D p := fullLevelCompletedStalk_charP p hN hlevel s sm
  let eA : ResidueField A ≃+* ResidueField D := RingEquiv.ofBijective
    (ResidueField.map (algebraMap A D)) (AdicCompletion.residueField_map_bijective A)
  let hresClosed : IsAlgClosed (ResidueField A) := IsAlgClosed.of_ringEquiv K _ (eA.trans eD).symm
  obtain ⟨W, hW, P, hh, _⟩ := component_completed_charts K N hN hlevel p V hss β
  let _ : W.IsElliptic := hW
  have hs : (W.map (residue D)).IsSupersingular p := by
    apply (WeierstrassCurve.isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero
      (W := W.map (residue D))).mpr
    change hasseCoeff p (W.map (residue D)) = 0
    rw [hasseCoeff_map, residue_eq_zero_iff, mem_maximalIdeal]
    exact hh.not_isUnit
  let P' : FamilyPullback W.toEllipticCurveGeom E (Spec.map (CommRingCat.ofHom (algebraMap A D))) :=
    IgusaStalkPlace.factorFamily P (FamilyPullback.canonical F g)
  let Q := IgusaResidualDisc.pointedModel W
  have hres : ∀ d : D, ∃ a : A, d - algebraMap A D a ∈ maximalIdeal D := by
    intro d
    obtain ⟨c, hc⟩ := (AdicCompletion.residueField_map_bijective A).surjective (residue D d)
    obtain ⟨a, rfl⟩ := residue_surjective (R := A) c
    rw [ResidueField.map_residue] at hc
    exact ⟨a, (residue_eq_zero_iff _).1 (by rw [map_sub, hc, sub_self])⟩
  have hmax : (maximalIdeal A).map (algebraMap A D) = maximalIdeal D :=
    AdicCompletion.maximalIdeal_eq_map.symm
  have hComplete : IsAdicComplete (maximalIdeal D) D := inferInstance
  have hFaithful : Module.FaithfullyFlat A D := inferInstance
  have H := @dvrDifferent_primitiveForget_named
    (stalkBase K N (classifyFullLevel β (closedPoint K))) D
    (@CommRingCat.instCommRingObjForgetRingHomCarrier (stalkBase K N (classifyFullLevel β (closedPoint K))))
    hDom hVal inferInstance inferInstance hDomD hValD hComplete hFaithful
    (family K N hN hlevel (classifyFullLevel β (closedPoint K))) W.toEllipticCurveGeom P' W hW
    p prime hpD hpDres (charLocal K N hN hlevel (classifyFullLevel β (closedPoint K)) p)
    Q hs hh hresClosed hmax hres n
  exact H

#print axioms wild_different

end
end IgusaComponentBranch
