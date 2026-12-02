import IgusaArithmeticTame
import IgusaGenericOrientation
import IgusaAuxiliaryAffineCurve
import IgusaAuxiliaryModuliCoarseTame

/-! # Arithmetic conjugation of an actual fine tame modular point -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve WeierstrassCurve.Affine IgusaPrincipalMass
open IgusaTameCuspInertia IgusaGenericOrientation IgusaTameAction IgusaMarkedTower
open IgusaAuxiliaryCurve IgusaGonality IgusaFullLevelUniversal IgusaAuxiliaryOrdinary IgusaAuxiliaryModuli
open scoped MatrixGroups WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] Classical.decEq

variable {k F L : Type} [Field k] [Field F] [Field L] [IsSepClosed L]
    [Algebra F L] {N : ℕ} [NeZero N]
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable (b : Spec (.of F) ⟶ Spec (.of k)) (hL : (N : L) ≠ 0)

/-- Applying field Galois to a modular full marking applies the actual
arithmetic action to its elliptic torsion basis. -/
theorem coordinateMark_map_extensionAut (σ : L ≃ₐ[F] L)
    (α : affineMarkingType (L := L) (N := N) E b) :
    coordinateMark E b ((ModuliProblem.gamma (Spec (.of k)) N).map
      (extensionAut E b σ.toAlgHom).op α) =
    conjugateTameMark E N hL σ (coordinateMark E b α) := by
  let β := (ModuliProblem.gamma (Spec (.of k)) N).map (extensionAut E b σ.toAlgHom).op α
  let W := E⁄L
  let A := fullLevelEquivBasis W N hL (coordinateMark E b α)
  let B := fullLevelEquivBasis W N hL (coordinateMark E b β)
  change coordinateMark E b β = _
  apply (fullLevelEquivBasis W N hL).injective
  rw [conjugateTameMark, Equiv.apply_symm_apply]
  change B = A.map (tameLinearAction E N σ)
  ext i : 1
  apply Subtype.ext
  rw [Module.Basis.map_apply, tameLinearAction_apply]
  dsimp only [A, B]
  rw [fullLevelEquivBasis_apply, E.torsionGaloisAction_apply_coe,
    E.pointGaloisAction_apply, fullLevelEquivBasis_apply]
  let P := (ModuliProblem.gammaEquiv (extensionModel (L := L) E b) α).val
    (.ofAdd (Module.Basis.finTwoProd (ZMod N) i))
  let e := W.toEllipticCurveGeomPointsMulEquiv
  let f := extensionAut E b σ.toAlgHom
  have H := pointsPullback_extensionAut E b σ.toAlgHom (e P).toAdd
  change EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
    (e.symm (Multiplicative.ofAdd (e P).toAdd)) = _ at H
  rw [ofAdd_toAdd, MulEquiv.symm_apply_apply] at H
  change (e ((ModuliProblem.gammaEquiv (extensionModel (L := L) E b) β).val
    (.ofAdd (Module.Basis.finTwoProd (ZMod N) i)))).toAdd = Point.map σ.toAlgHom (e P).toAdd
  rw [show β = (ModuliProblem.gamma (Spec (.of k)) N).map f.op α from rfl,
    ModuliProblem.gammaEquiv_map, MonoidHom.comp_apply]
  change (e (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total P)).toAdd = _
  rw [H]
  change (e (e.symm (Multiplicative.ofAdd (Point.map σ.toAlgHom (e P).toAdd)))).toAdd = _
  rw [MulEquiv.apply_symm_apply]
  rfl

variable [IsAlgClosed k] [Algebra k F] [Algebra k L] [IsScalarTower k F L]
variable {p : ℕ} [Fact p.Prime] [CharP k p] (T : Mark k p N)

/-- The Galois conjugate of an actual fine tame point over the extension field
is obtained by the finite arithmetic change of marking. -/
theorem tameFinePoint_galoisOrbit (α : affineMarkingType (L := L) (N := N) E b)
    (a : Spec (.of L) ⟶ T.base) (ha : a ≫ T.inclusion = classifyFullLevel α)
    (σ : L ≃ₐ[F] L) :
    let β := coordinateMark E b α
    let B := fullLevelEquivBasis (E⁄L) N hL β
    let ρ := geometricTameAction (k := k) E N B hL
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a =
      a ≫ componentMap T.tame T.fine T.point (Theorem12.tameComponent_stable T) (ρ σ) := by
  dsimp only
  let β := coordinateMark E b α
  let B := fullLevelEquivBasis (E⁄L) N hL β
  let ρ := geometricTameAction (k := k) E N B hL
  have h : (ModuliProblem.gamma (Spec (.of k)) N).map (extensionAut E b σ.toAlgHom).op α =
      changeMark (Matrix.SpecialLinearGroup.toGL (ρ σ)) α := by
    apply (coordinateMark E b).injective
    have hg : Matrix.SpecialLinearGroup.toGL (ρ σ) = tameGLAction E N B σ :=
      toGL_tameSLAction E N B hL _ σ
    rw [coordinateMark_map_extensionAut E b hL, coordinateMark_changeMark,
      conjugateTameMark_eq_changeMark E N hL, hg]
  have hx := classifyFullLevel_comp_schemeIso_of_marking_transport E b σ.toAlgHom
    T.tame T.fine _ α h
  apply (cancel_mono T.inclusion).mp
  change (autBase σ.toAlgHom ≫ a) ≫ T.inclusion =
    (a ≫ componentMap T.tame T.fine T.point (Theorem12.tameComponent_stable T) (ρ σ)) ≫ T.inclusion
  rw [Category.assoc, ha, Category.assoc, componentMap_over, ← Category.assoc, ha]
  exact hx.symm

/-- The arithmetic change of marking also agrees with the actual cartesian
family arrow over the chosen fine component. -/
theorem tameFineFamily_galoisOrbit (α : affineMarkingType (L := L) (N := N) E b)
    (f : extensionModel (L := L) E b ⟶ markedFamily T)
    (hf : (ModuliProblem.gamma (Spec (.of k)) N).map f.op (componentUniversalMark T) = α)
    (σ : L ≃ₐ[F] L) :
    let β := coordinateMark E b α
    let B := fullLevelEquivBasis (E⁄L) N hL β
    let ρ := geometricTameAction (k := k) E N B hL
    f ≫ componentFamilyMap T.tame T.fine T.point (Theorem12.tameComponent_stable T) (ρ σ) =
      extensionAut E b σ.toAlgHom ≫ f := by
  dsimp only
  let β := coordinateMark E b α
  let B := fullLevelEquivBasis (E⁄L) N hL β
  let ρ := geometricTameAction (k := k) E N B hL
  let P := ModuliProblem.gamma (Spec (.of k)) N
  let g := Matrix.SpecialLinearGroup.toGL (ρ σ)
  let c := componentFamilyMap T.tame T.fine T.point (Theorem12.tameComponent_stable T) (ρ σ)
  let j := (universalFamily k N T.tame T.fine).baseChangeFunctorHom (Over.mk T.inclusion)
  let M := universalMark k N T.tame T.fine
  let v := familyMap T.tame T.fine g
  let t := extensionAut E b σ.toAlgHom
  have he : c ≫ j = j ≫ v :=
    componentFamilyMap_comp T.tame T.fine T.point (Theorem12.tameComponent_stable T) (ρ σ)
  have ht : P.map t.op α = changeMark g α := by
    apply (coordinateMark E b).injective
    have hg : g = tameGLAction E N B σ := toGL_tameSLAction E N B hL _ σ
    change coordinateMark E b (P.map t.op α) = coordinateMark E b (changeMark g α)
    rw [coordinateMark_map_extensionAut E b hL, coordinateMark_changeMark,
      conjugateTameMark_eq_changeMark E N hL, hg]
  have hL : P.map ((f ≫ c) ≫ j).op M = changeMark g α := by
    rw [Category.assoc, he, ← Category.assoc, op_comp, Functor.map_comp_apply]
    change P.map (f ≫ j).op (P.map v.op M) = _
    rw [show P.map v.op M = changeMark g M from familyMap_mark T.tame T.fine g,
      ← changeMark_map, op_comp, Functor.map_comp_apply]
    exact congrArg (changeMark g) hf
  have hR : P.map ((t ≫ f) ≫ j).op M = changeMark g α := by
    rw [Category.assoc, op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply]
    exact (congrArg (P.map t.op) hf).trans ht
  have C (d : extensionModel (L := L) E b ⟶ universalFamily k N T.tame T.fine)
      (hd : P.map d.op M = changeMark g α) :
      d.base = classifyFullLevel (changeMark g α) ∧ P.map d.op M = changeMark g α := by
    refine ⟨?_, hd⟩
    rw [← hd, classifyFullLevel_map, classify_universalMark]
    exact (Category.comp_id _).symm
  have hEq : (f ≫ c) ≫ j = (t ≫ f) ≫ j :=
    (existsUnique_universalFamily k N T.tame T.fine (changeMark g α)).unique
      (C _ hL) (C _ hR)
  have : IsOpenImmersion j.total := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) j.isPullback.flip
    (show IsOpenImmersion T.inclusion from inferInstance)
  apply EllObj.hom_ext
  exact (cancel_mono j.total).mp (congrArg EllObj.Hom.total hEq)

#print axioms coordinateMark_map_extensionAut
#print axioms tameFinePoint_galoisOrbit
#print axioms tameFineFamily_galoisOrbit

end
end IgusaArithmetic
