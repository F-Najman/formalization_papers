import IgusaTameAction

/-! # The Weil pairing for the change-of-mark action -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open TauCeti.Isogeny WeierstrassCurve IgusaPrincipalMass NajmanSupersingular
open scoped MatrixGroups

namespace IgusaTameAction

noncomputable section

universe u

variable {K : Type u} [Field K] [IsSepClosed K] [DecidableEq K] {N : ℕ} [NeZero N]
    (W : WeierstrassCurve K) [W.IsElliptic] (hN : (N : K) ≠ 0)

private abbrev Mark := (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W))
private abbrev Std := Module.Basis.finTwoProd (ZMod N)

private def markPointHom (β : Mark (N := N) W) : (ZMod N × ZMod N) →+ W.toAffine.Point :=
  MonoidHom.toAdditive (W.toEllipticCurveGeomPointsMulEquiv.toMonoidHom.comp
    (ModuliProblem.gammaEquiv (weierstrassEllObj W) β).val)

private theorem markPointHom_eq (β : Mark (N := N) W) :
    let b := fullLevelEquivBasis W N hN β
    let e := (Std (N := N)).equiv b (Equiv.refl _)
    markPointHom W β = (AddSubgroup.subtype _).comp e.toLinearMap.toAddMonoidHom := by
  dsimp only
  let b := fullLevelEquivBasis W N hN β
  let b₀ := Std (N := N)
  let e := b₀.equiv b (Equiv.refl _)
  let pt := (AddSubgroup.subtype _).comp e.toLinearMap.toAddMonoidHom
  have he (i : Fin 2) : markPointHom W β (b₀ i) = pt (b₀ i) := by
    change markPointHom W β (b₀ i) = (e (b₀ i)).val
    rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    exact (fullLevelEquivBasis_apply W N hN β i).symm
  apply AddMonoidHom.ext
  intro a
  change markPointHom W β a = pt a
  have ha : a = a.1.val • b₀ 0 + a.2.val • b₀ 1 := by
    rcases a with ⟨x, y⟩
    ext <;> simp [b₀, Std, nsmul_eq_mul]
  calc
    markPointHom W β a = markPointHom W β (a.1.val • b₀ 0 + a.2.val • b₀ 1) :=
      congrArg (markPointHom W β) ha
    _ = pt (a.1.val • b₀ 0 + a.2.val • b₀ 1) := by simp only [map_add, map_nsmul, he]
    _ = pt a := congrArg pt ha.symm

/-- On geometric points the modular change of marking is the actual change of torsion basis. -/
theorem basis_changeMark (g : GL (Fin 2) (ZMod N)) (β : Mark (N := N) W) :
    fullLevelEquivBasis W N hN (changeMark g β) =
      basisMatrixEquiv (fullLevelEquivBasis W N hN β) g := by
  let b := fullLevelEquivBasis W N hN β
  let b₀ := Std (N := N)
  let e := b₀.equiv b (Equiv.refl _)
  let a := b₀.toGL.symm g
  let f := e.symm.trans (a.trans e)
  have hb : b = b₀.map e := by
    ext i
    simp [e]
  have ha : b.toGL f = g := by
    apply Units.ext
    have hfa : e.symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e.toLinearMap = a.toLinearMap := by
      apply LinearMap.ext
      intro x
      change e.symm (e (a (e.symm (e x)))) = a x
      rw [e.symm_apply_apply, e.symm_apply_apply]
    rw [Module.Basis.coe_toGL, hb, LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right,
      hfa, ← Module.Basis.coe_toGL b₀ a, MulEquiv.apply_symm_apply]
  have hf : b.toGL.symm g = f := by rw [← ha, MulEquiv.symm_apply_apply]
  ext i : 1
  apply Subtype.ext
  rw [fullLevelEquivBasis_apply, changeMark, ModuliProblem.gammaEquiv_gammaAction_hom_app]
  change markPointHom W β (a (b₀ i)) = ((b.toGL.symm g) (b i)).val
  rw [markPointHom_eq W hN β, hf]
  change (e (a (b₀ i))).val = (f (b i)).val
  rw [hb]
  simp [f]

/-- Changing the marking scales the Weil pairing by the determinant of the matrix. -/
theorem pairing_changeMark (g : GL (Fin 2) (ZMod N)) (β : Mark (N := N) W) :
    fullLevelWeilPairing W N hN (changeMark g β) =
      (Matrix.GeneralLinearGroup.det g : ZMod N) • fullLevelWeilPairing W N hN β := by
  let b := fullLevelEquivBasis W N hN β
  let ω := weilPairingBilin W N hN
  change ω (fullLevelEquivBasis W N hN (changeMark g β) 0)
    (fullLevelEquivBasis W N hN (changeMark g β) 1) = _ • ω (b 0) (b 1)
  rw [basis_changeMark W hN]
  exact pairing_basisMatrixEquiv b (ω := ω) (isAlt_weilPairingBilin W N hN) g

/-- The determinant-one part of the change-of-basis action preserves the Weil pairing. -/
theorem pairing_changeMark_sl (g : SL(2, ZMod N)) (β : Mark (N := N) W) :
    fullLevelWeilPairing W N hN (changeMark (Matrix.SpecialLinearGroup.toGL g) β) =
      fullLevelWeilPairing W N hN β := by
  rw [pairing_changeMark]
  change ((g : Matrix (Fin 2) (Fin 2) (ZMod N)).det) • _ = _
  rw [g.property, one_smul]

#print axioms basis_changeMark
#print axioms pairing_changeMark_sl

end
end IgusaTameAction
