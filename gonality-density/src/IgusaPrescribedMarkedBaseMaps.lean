import IgusaPrescribedSplitSections
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange

/-! # The prescribed marked value under coefficient maps -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaTameCuspInertia NajmanSupersingular

namespace IgusaPrescribedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3500

attribute [local instance] Classical.decEq

variable {K : Type} [Field K] {N : ℕ} [NeZero N]

private abbrev model {A : Type} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]
    (b : Spec (.of A) ⟶ Spec (.of K)) := EllObj.mk _ b W.toEllipticCurveGeom

private abbrev Mark {A : Type} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]
    (b : Spec (.of A) ⟶ Spec (.of K)) := (ModuliProblem.gamma (Spec (.of K)) N).obj (op (model W b))

section Points

variable {F : Type} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- The affine coordinates of a labelled point of a field-valued full marking. -/
def markedAffinePoint (b : Spec (.of F) ⟶ Spec (.of K)) (α : Mark (N := N) W b)
    (v : ZMod N × ZMod N) : W.toAffine.Point :=
  (W.toEllipticCurveGeomPointsMulEquiv
    ((ModuliProblem.gammaEquiv (model W b) α).val (.ofAdd v))).toAdd

private theorem projModelPoints_zero :
    (W.projModelPointsEquiv.symm (0 : W.toAffine.Point)).val = W.projModelZero :=
  congrArg Subtype.val
    (W.projModelPointsEquiv.symm_apply_eq.mpr W.projModelPointsEquiv_projModelZero.symm)

private theorem projModelPoints_some {x y : F} (h : W.toAffine.Nonsingular x y) :
    (W.projModelPointsEquiv.symm (.some x y h)).val = W.projModelAffinePoint h.1 := by
  let p : {g : Spec (.of F) ⟶ W.projModel // g ≫ W.projModelOver = 𝟙 _} :=
    ⟨W.projModelAffinePoint h.1, W.projModelAffinePoint_projModelOver h.1⟩
  have hp : W.projModelPointsEquiv p = .some x y h := by
    let hP : (W.toProjective.map (RingHom.id F)).Equation ![x, y, 1] :=
      (Projective.equation_some (W' := W.toProjective.map (RingHom.id F)) x y).mpr h.1
    have hu : IsUnit (![x, y, 1] (2 : Fin 3)) := by simp
    exact (W.projModelPointsEquiv_projModelPoint hP hu).trans
      (Projective.Point.toAffine_some ((Projective.nonsingular_some x y).mpr h))
  exact congrArg Subtype.val (W.projModelPointsEquiv.symm_apply_eq.mpr hp.symm)

variable {L : Type} [Field L] (f : F →+* L)

private theorem projected_point_mapAlong (P : W.toAffine.Point) :
    ((W.map f).projModelPointsEquiv.symm (P.mapAlong f f.injective)).val ≫
        W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom f) ≫ (W.projModelPointsEquiv.symm P).val := by
  rcases P with _ | ⟨x, y, h⟩
  · change ((W.map f).projModelPointsEquiv.symm (0 : (W.map f).toAffine.Point)).val ≫
        W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom f) ≫ (W.projModelPointsEquiv.symm 0).val
    rw [projModelPoints_zero, projModelPoints_zero]
    exact projModelZero_projModelBaseChange W f
  · rw [Point.mapAlong_some, projModelPoints_some, projModelPoints_some]
    exact projModelAffinePoint_projModelBaseChange W f h.1

private theorem point_pullback_localWeierstrassBaseChange
    (b : Spec (.of F) ⟶ Spec (.of K))
    (P : 𝟙_ (Over (Spec (.of F))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap) :
    let a := localWeierstrassBaseChange W b f
    ((W.map f).toEllipticCurveGeomPointsMulEquiv
        (EllipticCurveGeom.pointsPullback a.isPullback a.zero_total P)).toAdd =
      (W.toEllipticCurveGeomPointsMulEquiv P).toAdd.mapAlong f f.injective := by
  dsimp only
  let a := localWeierstrassBaseChange W b f
  let Q : 𝟙_ (Over (Spec (.of L))) ⟶ Over.mk (W.map f).toEllipticCurveGeom.structureMap :=
    EllipticCurveGeom.pointsPullback a.isPullback a.zero_total P
  let P₀ := (W.toEllipticCurveGeomPointsMulEquiv P).toAdd
  let Q₀ := ((W.map f).toEllipticCurveGeomPointsMulEquiv Q).toAdd
  have hp := W.toEllipticCurveGeomPointsMulEquiv_symm_apply_left (.ofAdd P₀)
  have hq := (W.map f).toEllipticCurveGeomPointsMulEquiv_symm_apply_left (.ofAdd Q₀)
  simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, P₀] at hp
  simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, Q₀] at hq
  have hc := EllipticCurveGeom.pointsPullback_left_comp a.isPullback a.zero_total P
  change Q.left ≫ ((W.map f).toEllipticCurveGeomIso.hom ≫ W.projModelBaseChange f ≫
    W.toEllipticCurveGeomIso.inv) = Spec.map (CommRingCat.ofHom f) ≫ P.left at hc
  have h₁ : ((W.map f).projModelPointsEquiv.symm Q₀).val ≫ W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom f) ≫ (W.projModelPointsEquiv.symm P₀).val := by
    apply (cancel_mono W.toEllipticCurveGeomIso.inv).mp
    rw [Category.assoc, Category.assoc, ← hp, ← hc, hq, Category.assoc, Iso.inv_hom_id_assoc]
  change Q₀ = P₀.mapAlong f f.injective
  apply (W.map f).projModelPointsEquiv.symm.injective
  apply Subtype.ext
  apply (W.isPullback_projModelBaseChange f).hom_ext
  · exact h₁.trans (projected_point_mapAlong W f P₀).symm
  · exact ((W.map f).projModelPointsEquiv.symm Q₀).property.trans
      ((W.map f).projModelPointsEquiv.symm (P₀.mapAlong f f.injective)).property.symm

/-- Coefficient change sends every labelled section to the point obtained by
mapping its affine coordinates along the coefficient homomorphism. -/
theorem markedAffinePoint_localMarkBaseChange
    (b : Spec (.of F) ⟶ Spec (.of K)) (α : Mark (N := N) W b) (v : ZMod N × ZMod N) :
    markedAffinePoint (W.map f) (Spec.map (CommRingCat.ofHom f) ≫ b)
      (localMarkBaseChange W b α f) v =
      Point.mapAlong f f.injective (markedAffinePoint W b α v) := by
  dsimp only [markedAffinePoint, localMarkBaseChange]
  rw [ModuliProblem.gammaEquiv_map, MonoidHom.comp_apply]
  exact point_pullback_localWeierstrassBaseChange W f b _

end Points

section Values

variable {F : Type} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
variable (b : Spec (.of F) ⟶ Spec (.of K)) (α : Mark (N := N) W b)

/-- The marked Weil value is the pairing of the points labelled by the two
standard lattice vectors. -/
theorem markedFieldWeilValue_eq_of_markedAffinePoints [IsSepClosed F] (hF : (N : F) ≠ 0)
    (P Q : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ))
    (hP : markedAffinePoint W b α ((Module.Basis.finTwoProd (ZMod N)) 0) = (P : W.toAffine.Point))
    (hQ : markedAffinePoint W b α ((Module.Basis.finTwoProd (ZMod N)) 1) = (Q : W.toAffine.Point)) :
    markedFieldWeilValue W b hF α = weilPairing W N hF P Q := by
  unfold markedFieldWeilValue fullLevelWeilPairing
  simp only [weilPairingBilin_apply]
  refine congrArg₂ (fun P Q ↦ weilPairing W N hF P Q) ?_ ?_
  · apply Subtype.ext
    rw [fullLevelEquivBasis_apply]
    change (W.toEllipticCurveGeomPointsMulEquiv
      ((ModuliProblem.gammaEquiv (weierstrassEllObj W)
        ((ModuliProblem.gammaEquiv (weierstrassEllObj W)).symm
          (ModuliProblem.gammaEquiv (model W b) α))).val
            (.ofAdd ((Module.Basis.finTwoProd (ZMod N)) 0)))).toAdd = _
    rw [Equiv.apply_symm_apply]
    exact hP
  · apply Subtype.ext
    rw [fullLevelEquivBasis_apply]
    change (W.toEllipticCurveGeomPointsMulEquiv
      ((ModuliProblem.gammaEquiv (weierstrassEllObj W)
        ((ModuliProblem.gammaEquiv (weierstrassEllObj W)).symm
          (ModuliProblem.gammaEquiv (model W b) α))).val
            (.ofAdd ((Module.Basis.finTwoProd (ZMod N)) 1)))).toAdd = _
    rw [Equiv.apply_symm_apply]
    exact hQ

/-- On a separably closed coefficient extension, the marked Weil value is
the pairing of the images of the two originally labelled rational points. -/
theorem markedFieldWeilValue_localMarkBaseChange {L : Type} [Field L] [IsSepClosed L]
    (f : F →+* L) (hL : (N : L) ≠ 0)
    (P Q : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ))
    (hP : markedAffinePoint W b α ((Module.Basis.finTwoProd (ZMod N)) 0) = (P : W.toAffine.Point))
    (hQ : markedAffinePoint W b α ((Module.Basis.finTwoProd (ZMod N)) 1) = (Q : W.toAffine.Point)) :
    markedFieldWeilValue (W.map f) (Spec.map (CommRingCat.ofHom f) ≫ b) hL
        (localMarkBaseChange W b α f) =
      weilPairing (W.map f) N hL (W.torsionMapAlong f N P) (W.torsionMapAlong f N Q) := by
  apply markedFieldWeilValue_eq_of_markedAffinePoints
  · rw [markedAffinePoint_localMarkBaseChange, hP]
    rfl
  · rw [markedAffinePoint_localMarkBaseChange, hQ]
    rfl

/-- The basis points supplied by the rational marked torsion enumeration give
exactly the geometric Weil value after extension of coefficients. -/
theorem markedFieldWeilValue_localMarkBaseChange_basis {L : Type} [Field L] [IsSepClosed L]
    (f : F →+* L) (hF : (N : F) ≠ 0) (hL : (N : L) ≠ 0) :
    let e := markedFieldTorsionEquiv N W b α hF
    markedFieldWeilValue (W.map f) (Spec.map (CommRingCat.ofHom f) ≫ b) hL
        (localMarkBaseChange W b α f) =
      weilPairing (W.map f) N hL (W.torsionMapAlong f N (e (1, 0)))
        (W.torsionMapAlong f N (e (0, 1))) := by
  dsimp only
  apply markedFieldWeilValue_localMarkBaseChange
  · simpa only [Module.Basis.finTwoProd_zero, markedAffinePoint, fullMarkingSections] using
      (markedFieldTorsionEquiv_apply_coe N W b α hF (1, 0)).symm
  · simpa only [Module.Basis.finTwoProd_one, markedAffinePoint, fullMarkingSections] using
      (markedFieldTorsionEquiv_apply_coe N W b α hF (0, 1)).symm

end Values

section Composition

variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
variable (W : WeierstrassCurve A) [W.IsElliptic]
variable (b : Spec (.of A) ⟶ Spec (.of K)) (α : Mark (N := N) W b)
variable (f : A →+* B) (g : B →+* D)

/-- Classifying maps of iterated coefficient changes agree with the map
of the composite coefficient change. -/
theorem classify_localMarkBaseChange_comp :
    classifyFullLevel (localMarkBaseChange (W.map f) (Spec.map (CommRingCat.ofHom f) ≫ b)
      (localMarkBaseChange W b α f) g) =
      classifyFullLevel (localMarkBaseChange W b α (g.comp f)) := by
  rw [classify_localMarkBaseChange, classify_localMarkBaseChange, classify_localMarkBaseChange,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

end Composition

/-- Over a separably closed field, the marked Weil values of iterated
coefficient change and the composite coefficient change agree. -/
theorem markedFieldWeilValue_localMarkBaseChange_comp
    (hN : (N : K) ≠ 0) (h3 : 3 ≤ N)
    {A B D : Type} [CommRing A] [CommRing B] [Field D] [IsSepClosed D]
    (W : WeierstrassCurve A) [W.IsElliptic] (b : Spec (.of A) ⟶ Spec (.of K))
    (α : Mark (N := N) W b) (f : A →+* B) (g : B →+* D) (hD : (N : D) ≠ 0) :
    markedFieldWeilValue ((W.map f).map g) (Spec.map (CommRingCat.ofHom g) ≫
        Spec.map (CommRingCat.ofHom f) ≫ b) hD
      (localMarkBaseChange (W.map f) (Spec.map (CommRingCat.ofHom f) ≫ b)
        (localMarkBaseChange W b α f) g) =
      markedFieldWeilValue (W.map (g.comp f)) (Spec.map (CommRingCat.ofHom (g.comp f)) ≫ b) hD
        (localMarkBaseChange W b α (g.comp f)) :=
  markedFieldWeilValue_eq_of_classify_eq hN h3 _ _ hD _ _
    (classify_localMarkBaseChange_comp W b α f g)

section Root

omit [NeZero N] in
/-- The prescribed root for a composite structural map is the image of the
original root under the corresponding composite of ring maps. -/
theorem markedFieldWeilRoot_localBaseChange {A L : Type} [CommRing A] [Field L]
    (b : Spec (.of A) ⟶ Spec (.of K)) (f : A →+* L) (ζ : Additive (rootsOfUnity N K)) :
    markedFieldWeilRoot (Spec.map (CommRingCat.ofHom f) ≫ b) ζ =
      Additive.ofMul (restrictRootsOfUnity (f.comp (Spec.preimage b).hom) N ζ.toMul) := by
  rw [markedFieldWeilRoot, Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp]
  rfl

omit [NeZero N] in
/-- The image of a prescribed root on a changed trait is obtained by mapping
the root on the original trait. -/
theorem markedFieldWeilRoot_localBaseChange_restrict {A L : Type} [CommRing A] [Field L]
    (b : Spec (.of A) ⟶ Spec (.of K)) (f : A →+* L) (ζ : Additive (rootsOfUnity N K)) :
    markedFieldWeilRoot (Spec.map (CommRingCat.ofHom f) ≫ b) ζ =
      Additive.ofMul (restrictRootsOfUnity f N
        (restrictRootsOfUnity (Spec.preimage b).hom N ζ.toMul)) := by
  rw [markedFieldWeilRoot_localBaseChange]
  apply congrArg Additive.ofMul
  apply Subtype.ext
  apply Units.ext
  simp only [restrictRootsOfUnity_coe_apply, RingHom.comp_apply]

omit [NeZero N] in
/-- The prescribed roots for iterated and composite base change agree. -/
theorem markedFieldWeilRoot_localBaseChange_comp {A B D : Type} [CommRing A] [CommRing B] [Field D]
    (b : Spec (.of A) ⟶ Spec (.of K)) (f : A →+* B) (g : B →+* D)
    (ζ : Additive (rootsOfUnity N K)) :
    markedFieldWeilRoot (Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) ≫ b) ζ =
      markedFieldWeilRoot (Spec.map (CommRingCat.ofHom (g.comp f)) ≫ b) ζ := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

end Root

#print axioms markedAffinePoint_localMarkBaseChange
#print axioms markedFieldWeilValue_localMarkBaseChange
#print axioms markedFieldWeilValue_localMarkBaseChange_basis
#print axioms markedFieldWeilValue_localMarkBaseChange_comp
#print axioms classify_localMarkBaseChange_comp
#print axioms markedFieldWeilRoot_localBaseChange
#print axioms markedFieldWeilRoot_localBaseChange_restrict
#print axioms markedFieldWeilRoot_localBaseChange_comp

end
end IgusaPrescribedPairing
