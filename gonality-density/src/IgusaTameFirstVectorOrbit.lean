import IgusaTameForgetOne
import IgusaTameCuspInertiaField
import IgusaTameDiagonalMass

/-! # The change-of-basis orbit of a prescribed first generator -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaTameAction IgusaTameForgetOne IgusaTameCuspInertia IgusaTameComponents
open scoped MatrixGroups

namespace IgusaTameFirstVectorOrbit

noncomputable section

universe u

variable {N : ℕ}

private theorem secondDiagonal_action (d : (ZMod N)ˣ) (a b : ZMod N) :
    zmodProdMulAutEquiv N (secondDiagonal N d) (Multiplicative.ofAdd (a, b)) =
      Multiplicative.ofAdd (a, (d : ZMod N) * b) := by
  rw [zmodProdMulAutEquiv_apply]
  change Multiplicative.ofAdd
    (diagGL ![(1 : (ZMod N)ˣ), d] 0 0 * a + diagGL ![(1 : (ZMod N)ˣ), d] 0 1 * b,
      diagGL ![(1 : (ZMod N)ˣ), d] 1 0 * a + diagGL ![(1 : (ZMod N)ˣ), d] 1 1 * b) = _
  simp [diagGL_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]

/-- Every invertible matrix fixing the first basis vector is a standard upper
unipotent times a matrix scaling the second basis vector. -/
theorem exists_upperUnipotent_mul_secondDiagonal (g : GL (Fin 2) (ZMod N))
    (hfix : zmodProdMulAutEquiv N g (Multiplicative.ofAdd (1, 0)) =
      Multiplicative.ofAdd (1, 0)) :
    ∃ (r : ZMod N) (d : (ZMod N)ˣ), upperUnipotent r * secondDiagonal N d = g := by
  rw [zmodProdMulAutEquiv_apply] at hfix
  have hcol : g 0 0 = 1 ∧ g 1 0 = 0 := by
    simpa using Prod.mk.inj (Multiplicative.ofAdd.injective hfix)
  let d := Matrix.GeneralLinearGroup.det g
  have hd : (d : ZMod N) = g 1 1 := by
    change (g : Matrix (Fin 2) (Fin 2) (ZMod N)).det = g 1 1
    rw [Matrix.det_fin_two, hcol.1, hcol.2, _root_.one_mul, mul_zero, sub_zero]
  let r := g 0 1 * ((d⁻¹ : (ZMod N)ˣ) : ZMod N)
  have hr : r * (d : ZMod N) = g 0 1 := by
    change g 0 1 * ((d⁻¹ : (ZMod N)ˣ) : ZMod N) * (d : ZMod N) = _
    rw [_root_.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, _root_.mul_one]
  refine ⟨r, d, (zmodProdMulAutEquiv N).injective ?_⟩
  apply MulEquiv.ext
  intro z
  rcases Multiplicative.ofAdd.surjective z with ⟨⟨a, b⟩, rfl⟩
  rw [map_mul, MulAut.mul_apply, secondDiagonal_action, upperUnipotent_apply,
    zmodProdMulAutEquiv_apply, hcol.1, hcol.2, _root_.one_mul, zero_mul, zero_add, ← hd,
    ← _root_.mul_assoc, hr]

variable {K L : Type u} [Field K] [Field L] [NeZero N]
variable (hN : (N : K) ≠ 0) (hL : (N : L) ≠ 0)
variable (s : Spec (.of L) ⟶ Spec (.of K)) (E : EllipticCurveGeom (Spec (.of L)))

private abbrev X := EllObj.mk (Spec (.of L)) s E

include hL in
/-- Two full markings with the same first generator differ by a standard
upper unipotent and a scaling of the second generator. The field of the
marked family need not be algebraically closed. -/
theorem exists_upperUnipotent_mul_secondDiagonal_changeMark
    (α β : (gamma (Spec (.of K)) N).obj (op (X s E)))
    (h : firstMark hN β = firstMark hN α) :
    ∃ (r : ZMod N) (d : (ZMod N)ˣ),
      changeMark (upperUnipotent r * secondDiagonal N d) α = β := by
  let a := gammaEquiv (X s E) α
  let b := gammaEquiv (X s E) β
  have ha := a.property.injective hL
  have hb := b.property.injective hL
  have hRange :=
    b.property.range_eq_ker.trans a.property.range_eq_ker.symm
  let aEquiv := MonoidHom.ofInjective (f := a.val) ha
  let bEquiv := MonoidHom.ofInjective (f := b.val) hb
  let transport := MulEquiv.subgroupCongr hRange
  let e := bEquiv.trans (transport.trans aEquiv.symm)
  have he (v : Multiplicative (ZMod N × ZMod N)) : a.val (e v) = b.val v := by
    change (aEquiv (aEquiv.symm (transport (bEquiv v)))).val = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  let g := (zmodProdMulAutEquiv N).symm e
  have hg : zmodProdMulAutEquiv N g = e := (zmodProdMulAutEquiv N).apply_symm_apply e
  have hfirst : b.val (Multiplicative.ofAdd (1, 0)) =
      a.val (Multiplicative.ofAdd (1, 0)) := by
    have hh := congrArg (fun marking ↦ (naiveLevelEquiv (X s E) marking).val (Multiplicative.ofAdd 1)) h
    exact (firstMark_apply hN β (Multiplicative.ofAdd 1)).symm.trans
      (hh.trans (firstMark_apply hN α (Multiplicative.ofAdd 1)))
  have hfix : zmodProdMulAutEquiv N g (Multiplicative.ofAdd (1, 0)) =
      Multiplicative.ofAdd (1, 0) := by
    rw [hg]
    exact ha ((he _).trans hfirst)
  obtain ⟨r, d, hgd⟩ := exists_upperUnipotent_mul_secondDiagonal g hfix
  refine ⟨r, d, ?_⟩
  rw [hgd]
  apply (gammaEquiv (X s E)).injective
  apply Subtype.ext
  rw [changeMark, gammaEquiv_gammaAction_hom_app]
  apply MonoidHom.ext
  intro v
  change a.val (zmodProdMulAutEquiv N g v) = b.val v
  rw [hg]
  exact he v

#print axioms exists_upperUnipotent_mul_secondDiagonal
#print axioms exists_upperUnipotent_mul_secondDiagonal_changeMark

end

end IgusaTameFirstVectorOrbit
