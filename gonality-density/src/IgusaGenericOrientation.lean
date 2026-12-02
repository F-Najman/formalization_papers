import IgusaTameCuspInertiaField
import IgusaTameActionPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois

/-! # The orientation of the generic full-level fibre over the first marking -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny
open WeierstrassCurve WeierstrassCurve.Affine NajmanSupersingular
open IgusaTameAction IgusaPrincipalMass
open IgusaTameCuspInertia
open scoped MatrixGroups

namespace IgusaGenericOrientation

noncomputable section

universe u

attribute [local instance] Classical.decEq

variable {K F L : Type u} [Field K] [Field F] [Field L] [Algebra F L]
variable {N : ℕ} [NeZero N] (W : WeierstrassCurve F) [W.IsElliptic]
variable (b : Spec (.of F) ⟶ Spec (.of K))

/-- The same geometric basis viewed over its field of coordinates. -/
def coordinateMark : affineMarkingType (L := L) (N := N) W b ≃
    (ModuliProblem.gamma (Spec (.of L)) N).obj
      (op (weierstrassEllObj (W.baseChange L))) :=
  (ModuliProblem.gammaEquiv (extensionModel (L := L) W b)).trans
    (ModuliProblem.gammaEquiv (weierstrassEllObj (W.baseChange L))).symm

theorem coordinateMark_changeMark (g : GL (Fin 2) (ZMod N))
    (α : affineMarkingType (L := L) (N := N) W b) :
    coordinateMark W b (changeMark g α) = changeMark g (coordinateMark W b α) := by
  let e := ModuliProblem.gammaEquiv (N := N) (weierstrassEllObj (W.baseChange L))
  let e' := ModuliProblem.gammaEquiv (N := N) (extensionModel (L := L) W b)
  have he (β : affineMarkingType (L := L) (N := N) W b) :
      e (coordinateMark W b β) = e' β := e.apply_symm_apply (e' β)
  apply e.injective
  apply Subtype.ext
  have hleft := congrArg Subtype.val (he (changeMark g α))
  have hright := congrArg Subtype.val (he α)
  change (e (coordinateMark W b (changeMark g α))).val =
    (ModuliProblem.gammaEquiv _ (changeMark g (coordinateMark W b α))).val
  rw [hleft]
  change (ModuliProblem.gammaEquiv _ (changeMark g α)).val = _
  rw [changeMark, changeMark, ModuliProblem.gammaEquiv_gammaAction_hom_app,
    ModuliProblem.gammaEquiv_gammaAction_hom_app]
  change (e' α).val.comp _ = (e (coordinateMark W b α)).val.comp _
  rw [hright]
  rfl

variable [IsSepClosed L] (hL : (N : L) ≠ 0)

/-- The Weil pairing for the two generators of an actual geometric marking is equivariant
under the coefficient automorphisms of its field of definition. -/
theorem pairing_map_extensionAut (σ : L ≃ₐ[F] L)
    (α : affineMarkingType (L := L) (N := N) W b) :
    fullLevelWeilPairing (W.baseChange L) N hL (coordinateMark W b
      ((ModuliProblem.gamma (Spec (.of K)) N).map (extensionAut W b σ.toAlgHom).op α)) =
    Additive.ofMul (restrictRootsOfUnity σ N
      (fullLevelWeilPairing (W.baseChange L) N hL (coordinateMark W b α)).toMul) := by
  let β := (ModuliProblem.gamma (Spec (.of K)) N).map (extensionAut W b σ.toAlgHom).op α
  let M := W.baseChange L
  let A := fullLevelEquivBasis M N hL (coordinateMark W b α)
  let B := fullLevelEquivBasis M N hL (coordinateMark W b β)
  have hB (i : Fin 2) : B i = Multiplicative.toAdd (W.torsionGaloisAction (N : ℤ) σ) (A i) := by
    apply Subtype.ext
    dsimp only [A, B]
    rw [fullLevelEquivBasis_apply, W.torsionGaloisAction_apply_coe, W.pointGaloisAction_apply,
      fullLevelEquivBasis_apply]
    let P := (ModuliProblem.gammaEquiv (extensionModel (L := L) W b) α).val
      (.ofAdd (Module.Basis.finTwoProd (ZMod N) i))
    let e := M.toEllipticCurveGeomPointsMulEquiv
    let f := extensionAut W b σ.toAlgHom
    have H := pointsPullback_extensionAut W b σ.toAlgHom (e P).toAdd
    change EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
      (e.symm (Multiplicative.ofAdd (e P).toAdd)) = _ at H
    rw [ofAdd_toAdd, MulEquiv.symm_apply_apply] at H
    change (e ((ModuliProblem.gammaEquiv (extensionModel (L := L) W b) β).val
      (.ofAdd (Module.Basis.finTwoProd (ZMod N) i)))).toAdd = Point.map σ.toAlgHom (e P).toAdd
    rw [show β = (ModuliProblem.gamma (Spec (.of K)) N).map f.op α from rfl,
      ModuliProblem.gammaEquiv_map, MonoidHom.comp_apply]
    change (e (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total P)).toAdd = _
    rw [H]
    change (e (e.symm (Multiplicative.ofAdd (Point.map σ.toAlgHom (e P).toAdd)))).toAdd = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  change weilPairingBilin M N hL (B 0) (B 1) =
    Additive.ofMul (restrictRootsOfUnity σ N (weilPairingBilin M N hL (A 0) (A 1)).toMul)
  rw [hB, hB]
  exact W.weilPairing_torsionGaloisAction N hL σ (A 0) (A 1)

omit [IsSepClosed L] in
/-- All roots of unity of order dividing `N` in the geometric field are fixed if the
base field contains an `N`th primitive root. -/
theorem restrictRootsOfUnity_eq_self (σ : L ≃ₐ[F] L) {ζ : F}
    (hζ : IsPrimitiveRoot ζ N) (a : rootsOfUnity N L) :
    restrictRootsOfUnity σ N a = a := by
  have hp := hζ.map_of_injective (algebraMap F L).injective
  have ha : ((a : Lˣ) : L) ^ N = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun z : Lˣ ↦ (z : L)) a.property
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one ha
  apply Subtype.ext
  apply Units.ext
  rw [restrictRootsOfUnity_coe_apply, ← hi, map_pow, σ.commutes]

/-- A Galois conjugacy between two geometric full markings preserves their orientation
when the base contains the prime-to-characteristic roots of unity. -/
theorem pairing_eq_of_conjugate (σ : L ≃ₐ[F] L) {ζ : F} (hζ : IsPrimitiveRoot ζ N)
    {α β : affineMarkingType (L := L) (N := N) W b}
    (h : (ModuliProblem.gamma (Spec (.of K)) N).map (extensionAut W b σ.toAlgHom).op α = β) :
    fullLevelWeilPairing (W.baseChange L) N hL (coordinateMark W b β) =
      fullLevelWeilPairing (W.baseChange L) N hL (coordinateMark W b α) := by
  rw [← h, pairing_map_extensionAut, restrictRootsOfUnity_eq_self σ hζ]
  rfl

include hL in
/-- If a coefficient automorphism fixes the `N`th roots of unity, any change of basis
realizing that automorphism on the full marking has determinant one. -/
theorem det_eq_one_of_conjugate_changeMark (σ : L ≃ₐ[F] L) {ζ : F}
    (hζ : IsPrimitiveRoot ζ N) (g : GL (Fin 2) (ZMod N))
    (α : affineMarkingType (L := L) (N := N) W b)
    (h : (ModuliProblem.gamma (Spec (.of K)) N).map (extensionAut W b σ.toAlgHom).op α =
      changeMark g α) : Matrix.GeneralLinearGroup.det g = 1 := by
  have H := pairing_eq_of_conjugate W b hL σ hζ h
  have hc := congrArg (fullLevelWeilPairing (W.baseChange L) N hL)
    (coordinateMark_changeMark W b g α)
  have hd := pairing_changeMark (W.baseChange L) hL g (coordinateMark W b α)
  let a := fullLevelEquivBasis (W.baseChange L) N hL (coordinateMark W b α)
  let ω := weilPairingBilin (W.baseChange L) N hL
  have hz : ((Matrix.GeneralLinearGroup.det g : ZMod N) - 1) • ω (a 0) (a 1) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact hd.symm.trans (hc.symm.trans H)
  have ha := isAlt_weilPairingBilin (W.baseChange L) N hL
  exact Units.ext (sub_eq_zero.mp
    (ha.eq_zero_of_smul_apply_basis_eq_zero a (separatingLeft_weilPairingBilin (W.baseChange L) N hL) hz))

#print axioms pairing_eq_of_conjugate
#print axioms det_eq_one_of_conjugate_changeMark

end
end IgusaGenericOrientation
