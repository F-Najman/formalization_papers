import IgusaArithmeticAdelic
import IgusaAdelicReductions

/-! # Reduction of the arithmetic Tate matrices and their determinant -/

open TauCeti WeierstrassCurve AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Classical MatrixGroups PadicInt WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

variable {F L : Type} [Field F] [Field L] [IsSepClosed L] [Algebra F L]
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable (q : ℕ) [Fact q.Prime] (hq : (q : L) ≠ 0) (n : ℕ)

private abbrev Points (E : WeierstrassCurve F) (L : Type) [Field L] [Algebra F L] :=
  (E⁄L).toAffine.Point

local notation "V" => TateModule q (Points E L)
local notation "T" => TateModuleLevel q (Points E L) n
local notation "B" => tamePadicBasis E q hq
local notation "R" => ZMod (q ^ n)

private instance levelNeZero : NeZero (q ^ n) :=
  ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩

private def reducedCoordinates : (Fin 2 → R) →ₗ[R] T :=
  (Pi.basisFun R (Fin 2)).constr R fun i ↦ TateModule.proj n (B i)

private theorem reducedCoordinates_proj (x : V) :
    reducedCoordinates E q hq n (fun i ↦ PadicInt.toZModPow n ((B).repr x i)) =
      TateModule.proj n x := by
  have h := congrArg (TateModule.proj n) ((B).sum_repr x)
  rw [map_sum] at h
  simpa only [reducedCoordinates, Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
    TateModule.proj_smul] using h

private theorem reducedCoordinates_bijective :
    Function.Bijective (reducedCoordinates E q hq n) := by
  have hc := (E⁄L).natCard_tateModuleLevel hq
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := TateModule.proj_surjective
      (TateModule.tateModuleTransition_surjective_of_natCard (Fact.out : q.Prime).ne_zero hc) n y
    exact ⟨_, (reducedCoordinates_proj E q hq n x).trans hx⟩
  · rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, hc]

/-- Reducing the chosen q-adic Tate basis gives a basis of the actual
q-power torsion. -/
def tameReductionBasis : Module.Basis (Fin 2) R T :=
  (Pi.basisFun R (Fin 2)).map
    (LinearEquiv.ofBijective _ (reducedCoordinates_bijective E q hq n))

@[simp] theorem tameReductionBasis_apply (i : Fin 2) :
    tameReductionBasis E q hq n i = TateModule.proj n (B i) := by
  rw [tameReductionBasis, Module.Basis.map_apply]
  change reducedCoordinates E q hq n ((Pi.basisFun R (Fin 2)) i) = _
  exact (Pi.basisFun R (Fin 2)).constr_basis R _ i

private theorem tameReductionBasis_repr (x : V) (i : Fin 2) :
    (tameReductionBasis E q hq n).repr (TateModule.proj n x) i =
      PadicInt.toZModPow n ((B).repr x i) := by
  let f := LinearEquiv.ofBijective _ (reducedCoordinates_bijective E q hq n)
  have he : f.symm (TateModule.proj n x) = fun j ↦ PadicInt.toZModPow n ((B).repr x j) :=
    (LinearEquiv.symm_apply_eq _).mpr (reducedCoordinates_proj E q hq n x).symm
  change (Pi.basisFun R (Fin 2)).repr (f.symm (TateModule.proj n x)) i = _
  rw [Pi.basisFun_repr, he]

/-- The arithmetic q-adic matrix reduces to the actual elliptic torsion action
in the projected basis at every q-power level. -/
theorem tamePadicAction_reduce (σ : L ≃ₐ[F] L) :
    Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := q) n)
      (tamePadicAction E q hq σ) =
    tameGLAction E (q ^ n) (tameReductionBasis E q hq n) σ := by
  apply Units.ext
  ext i j
  let b := tameReductionBasis E q hq n
  let a := (B).toGL.symm (tamePadicAction E q hq σ)
  change PadicInt.toZModPow n ((tamePadicAction E q hq σ).val i j) =
    (b.toGL (tameLinearAction E (q ^ n) σ)).val i j
  have ha : tamePadicAction E q hq σ = (B).toGL a :=
    (MulEquiv.apply_symm_apply _ _).symm
  rw [ha, Module.Basis.coe_toGL, Module.Basis.coe_toGL,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change PadicInt.toZModPow n ((B).repr (a (B j)) i) =
    b.repr (tameLinearAction E (q ^ n) σ (b j)) i
  rw [tamePadicAction_apply E q hq σ (B j)]
  change _ = (tameReductionBasis E q hq n).repr
    (tameLinearAction E (q ^ n) σ (tameReductionBasis E q hq n j)) i
  rw [tameReductionBasis_apply, tameLinearAction_tateModule_proj, tameReductionBasis_repr]

/-- When the constants are algebraically closed, the actual prime-adic matrix
has determinant one, as seen at each finite reduction. -/
theorem tamePadicAction_det_one {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k F] [Algebra k L] [IsScalarTower k F L] (σ : L ≃ₐ[F] L) :
    Matrix.GeneralLinearGroup.det (tamePadicAction E q hq σ) = 1 := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let r := PadicInt.toZModPow (p := q) n
  have hqn : ((q ^ n : ℕ) : L) ≠ 0 := by
    simpa only [Nat.cast_pow] using pow_ne_zero n hq
  let a := geometricTameAction (k := k) E (q ^ n) (tameReductionBasis E q hq n) hqn
  have he : Matrix.SpecialLinearGroup.toGL (a σ) =
      Matrix.GeneralLinearGroup.map r (tamePadicAction E q hq σ) := by
    rw [tamePadicAction_reduce E q hq n σ]
    exact toGL_tameSLAction E (q ^ n) (tameReductionBasis E q hq n) hqn _ σ
  change r ((tamePadicAction E q hq σ).val.det) = r 1
  rw [r.map_det, map_one]
  change (Matrix.GeneralLinearGroup.map r (tamePadicAction E q hq σ)).val.det = 1
  rw [← he]
  exact (a σ).property

section Geometric

variable {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k F] [Algebra k L] [IsScalarTower k F L]

/-- The arithmetic prime-adic representation on the determinant-one component. -/
def tamePadicSLAction : (L ≃ₐ[F] L) →* SL(2, ℤ_[q]) :=
  Matrix.SpecialLinearGroup.toGLKerEquiv.symm.toMonoidHom.comp
    ((tamePadicAction E q hq).codRestrict Matrix.GeneralLinearGroup.det.ker
      (fun σ ↦ MonoidHom.mem_ker.mpr (tamePadicAction_det_one E q hq (k := k) σ)))

@[simp] theorem toGL_tamePadicSLAction (σ : L ≃ₐ[F] L) :
    Matrix.SpecialLinearGroup.toGL (tamePadicSLAction E q hq (k := k) σ) =
      tamePadicAction E q hq σ :=
  congrArg Subtype.val
    (Matrix.SpecialLinearGroup.toGLKerEquiv.apply_symm_apply
      (((tamePadicAction E q hq).codRestrict Matrix.GeneralLinearGroup.det.ker
        (fun τ ↦ MonoidHom.mem_ker.mpr (tamePadicAction_det_one E q hq (k := k) τ))) σ))

/-- The reduction of the determinant-one prime-adic action is the finite
elliptic Galois action in the projected basis. -/
theorem tamePadicSLAction_reduce (hqn : ((q ^ n : ℕ) : L) ≠ 0) (σ : L ≃ₐ[F] L) :
    Matrix.SpecialLinearGroup.map (PadicInt.toZModPow (p := q) n)
      (tamePadicSLAction E q hq (k := k) σ) =
    geometricTameAction (k := k) E (q ^ n) (tameReductionBasis E q hq n) hqn σ := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  let r := PadicInt.toZModPow (p := q) n
  let a := tamePadicSLAction E q hq (k := k) σ
  have he : Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map r a) =
      Matrix.GeneralLinearGroup.map r (Matrix.SpecialLinearGroup.toGL a) := Units.ext rfl
  change Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map r a) = _
  rw [he, show Matrix.SpecialLinearGroup.toGL a = _ from toGL_tamePadicSLAction E q hq (k := k) σ,
    tamePadicAction_reduce]
  exact (toGL_tameSLAction E (q ^ n) (tameReductionBasis E q hq n) hqn _ σ).symm

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The full arithmetic product takes values in the group S of Remark 7.7(c)
when the field of constants is algebraically closed. -/
def geometricAdelicAction (hE : Transcendental k E.j) :
    (L ≃ₐ[F] L) →* IgusaAdelic.S p :=
  (ordinaryVerschiebungPadicAction E.toEllipticCurveGeom p
    (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F))
    (isGeometricallyOrdinary_of_transcendental_j (p := p) E hE)).prod
    { toFun := fun σ q ↦ tamePadicSLAction (k := k) E q.val
        (cast_ne_zero_of_otherPrime (F := F) (L := L) (p := p)
          ⟨q.val, q.property.1⟩ q.property.2) σ
      map_one' := funext fun _ ↦ map_one _
      map_mul' := fun σ τ ↦ funext fun _ ↦ map_mul _ σ τ }

/-- The wild factor of the shared finite reduction is the actual action on
the kernel of the iterated Verschiebung. -/
theorem geometricAdelicAction_reduction_wild (hE : Transcendental k E.j)
    (M : IgusaAdelic.Level p) (σ : L ≃ₐ[F] L) :
    (IgusaAdelic.reduction M (geometricAdelicAction E (p := p) hE σ)).1 =
      ordinaryVerschiebungAction E.toEllipticCurveGeom p
        (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F)) M.e
        (isGeometricallyOrdinary_of_transcendental_j (p := p) E hE) σ :=
  ordinaryVerschiebungPadicAction_spec E.toEllipticCurveGeom p _
    (isGeometricallyOrdinary_of_transcendental_j (p := p) E hE) M.e σ

/-- At each prime of a composite tame level the shared finite reduction is
the elliptic torsion action in the projected basis. -/
theorem geometricAdelicAction_reduction_prime (hE : Transcendental k E.j)
    (M : IgusaAdelic.Level p) (q : M.N.primeFactors) (σ : L ≃ₐ[F] L) :
    let i := IgusaAdelic.factorPrime M.tame q
    let hq : (q.val : L) ≠ 0 :=
      cast_ne_zero_of_otherPrime (F := F) (L := L) (p := p) ⟨i.val, i.property.1⟩ i.property.2
    let n := M.N.factorization q
    let hqn : ((q.val ^ n : ℕ) : L) ≠ 0 := by
      simpa only [Nat.cast_pow] using pow_ne_zero n hq
    Matrix.SpecialLinearGroup.map
      (ZMod.castHom (IgusaAdelic.factorPower_dvd M.pos.ne' q) (ZMod (q.val ^ n)))
      (IgusaAdelic.reduction M (geometricAdelicAction E (p := p) hE σ)).2 =
        geometricTameAction (k := k) E (q.val ^ n) (tameReductionBasis E q.val hq n) hqn σ := by
  dsimp only
  rw [show (IgusaAdelic.reduction M (geometricAdelicAction E (p := p) hE σ)).2 =
    IgusaAdelic.tameReduction M.pos.ne' M.tame (geometricAdelicAction E (p := p) hE σ).2 from rfl,
    IgusaAdelic.tameReduction_apply_prime]
  exact tamePadicSLAction_reduce E _ _ _ _ σ

end Geometric

#print axioms tamePadicAction_reduce
#print axioms tamePadicAction_det_one
#print axioms tamePadicSLAction_reduce
#print axioms geometricAdelicAction
#print axioms geometricAdelicAction_reduction_wild
#print axioms geometricAdelicAction_reduction_prime

end
end IgusaArithmetic
