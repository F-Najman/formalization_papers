import IgusaPrimeRatioGeneric
import IgusaPrimeRatioLevelNorm
import IgusaTameCuspUnipotent
import IgusaTameGenusTateNorm
import IgusaTameGenusPrimeBound

/-! # Evaluation of the component ratio on the translated Tate marking -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve WeierstrassCurve.Affine IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaTameCuspInertia IgusaTameGenus IgusaMarkedTower IgusaTameAction IgusaGonality
open scoped MatrixGroups LaurentSeries

namespace IgusaPrimeRatio

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {N : ℕ} [NeZero N]

local instance : NormedField (BaseLaurent K) := laurentNormedField K
local instance : Field (CuspLevel K N) := levelField K N
local instance : Algebra (BaseLaurent K) (CuspLevel K N) := levelAlgebra K N
local instance : Algebra K (CuspLevel K N) := levelConstantAlgebra K N
local instance : Module.Finite (BaseLaurent K) (CuspLevel K N) := levelFinite K N
local instance : Algebra.IsAlgebraic (BaseLaurent K) (CuspLevel K N) := levelAlgebraic K N
local instance : NontriviallyNormedField (BaseLaurent K) := laurentNontriviallyNormedField K
local instance : NormedField (CuspLevel K N) := levelNormedField K N
local instance : NormedAlgebra (BaseLaurent K) (CuspLevel K N) := levelNormedAlgebra K N
local instance : CompleteSpace (CuspLevel K N) := levelComplete K N
local instance : IsUltrametricDist (CuspLevel K N) := levelUltrametric K N
attribute [local instance] Classical.decEq

variable (ζ : rootsOfUnity N K) (hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N)

private theorem basisPoint_cuspMark (hN : (N : K) ≠ 0) (v : ZMod N × ZMod N) :
    basisPoint (cuspMark K N ζ hζ hN) v = cuspAffineMark K N ζ hζ v := by
  exact affineMarking_value _ _ _ _ _ v

private theorem cuspAffineMark_eq_unit (v : ZMod N × ZMod N) :
    cuspAffineMark K N ζ hζ v =
      tateUnitHom (CuspLevel K N) (cuspPeriod K) (cuspPeriod_norm_lt_one K)
        (Additive.ofMul (tateVectorUnit ζ v)) := by
  have hv : v.1.val • ((1, 0) : ZMod N × ZMod N) +
      v.2.val • ((0, 1) : ZMod N × ZMod N) = v := by
    ext <;> simp [nsmul_eq_mul]
  conv_lhs => rw [← hv, map_add, map_nsmul, map_nsmul]
  rw [cuspAffineMark, tateAffineMark_first, tateAffineMark_second]
  let f := tateUnitHom (CuspLevel K N) (cuspPeriod K) (cuspPeriod_norm_lt_one K)
  change v.1.val • f (Additive.ofMul (cuspRootOfUnity K N ζ)) +
    v.2.val • f (Additive.ofMul (cuspPeriodRoot K N)) = f _
  rw [← f.map_nsmul, ← f.map_nsmul, ← f.map_add]
  rfl

private theorem affineX_tateUnit (u : (CuspLevel K N)ˣ)
    (hu : tateUnitHom (CuspLevel K N) (cuspPeriod K) (cuspPeriod_norm_lt_one K)
      (Additive.ofMul u) ≠ 0) :
    affineX (tateUnitHom (CuspLevel K N) (cuspPeriod K) (cuspPeriod_norm_lt_one K)
      (Additive.ofMul u)) = tateUniformizationX (tatePeriod K N) u := by
  rw [tateUnitHom_ofMul] at hu ⊢
  let q := cuspPeriod K
  let hq := cuspPeriod_norm_lt_one K
  let U := tateUniformizationBaseChange (CuspLevel K N) q hq u
  change U ≠ 0 at hu
  change affineX U = _
  cases hU : U with
  | zero => exact (hu hU).elim
  | some x y h =>
    have H := (tateUniformizationBaseChange_eq_some_iff (CuspLevel K N) q hq u h).mp hU
    rw [affineX_some, ← H.2.1]
    rfl

private theorem cuspAffineMark_ne_zero {v : ZMod N × ZMod N} (hv : v ≠ 0) :
    cuspAffineMark K N ζ hζ v ≠ 0 :=
  fun h => by
    have hi : Function.Injective (cuspAffineMark K N ζ hζ) := tateAffineMark_injective ..
    exact hv (hi (h.trans (map_zero (cuspAffineMark K N ζ hζ)).symm))

private theorem affineX_cuspAffineMark {v : ZMod N × ZMod N} (hv : v ≠ 0) :
    affineX (cuspAffineMark K N ζ hζ v) =
      tateUniformizationX (tatePeriod K N) (tateVectorUnit ζ v) := by
  have h := cuspAffineMark_ne_zero ζ hζ hv
  rw [cuspAffineMark_eq_unit] at h ⊢
  exact affineX_tateUnit _ h

private theorem affineX_cuspAffineMark_double {v : ZMod N × ZMod N} (hv : v + v ≠ 0) :
    affineX (cuspAffineMark K N ζ hζ v + cuspAffineMark K N ζ hζ v) =
      tateUniformizationX (tatePeriod K N) (tateVectorUnit ζ v ^ 2) := by
  have h := cuspAffineMark_ne_zero ζ hζ hv
  rw [map_add, cuspAffineMark_eq_unit] at h
  rw [cuspAffineMark_eq_unit]
  let f := tateUnitHom (CuspLevel K N) (cuspPeriod K) (cuspPeriod_norm_lt_one K)
  let u := tateVectorUnit ζ v
  change f (Additive.ofMul u) + f (Additive.ofMul u) ≠ 0 at h
  change affineX (f (Additive.ofMul u) + f (Additive.ofMul u)) = _
  rw [← f.map_add] at h ⊢
  have he : Additive.ofMul u + Additive.ofMul u = Additive.ofMul (u ^ 2) := by
    change Additive.ofMul (u * u) = _
    rw [pow_two]
  rw [he] at h ⊢
  exact affineX_tateUnit _ h

private theorem basisPoint_changeMark (hN : (N : K) ≠ 0) (g : GL (Fin 2) (ZMod N))
    (v : ZMod N × ZMod N) :
    basisPoint (changeMark g (cuspMark K N ζ hζ hN)) v =
      cuspAffineMark K N ζ hζ
        ((zmodProdMulAutEquiv N g) (Multiplicative.ofAdd v)).toAdd := by
  rw [← basisPoint_cuspMark ζ hζ hN]
  let W := (cuspEquation K).baseChange (CuspLevel K N)
  let E := extensionModel (L := CuspLevel K N) (cuspEquation K) (cuspBase K)
  let α := cuspMark K N ζ hζ hN
  change (W.toEllipticCurveGeomPointsMulEquiv
    ((ModuliProblem.gammaEquiv E (changeMark g α)).val (.ofAdd v))).toAdd =
    (W.toEllipticCurveGeomPointsMulEquiv
      ((ModuliProblem.gammaEquiv E α).val ((zmodProdMulAutEquiv N g) (.ofAdd v)))).toAdd
  rw [changeMark, ModuliProblem.gammaEquiv_gammaAction_hom_app, MonoidHom.comp_apply]
  rfl

variable {p : ℕ} (T : Mark K p N)

private theorem classify_translate (hs : T.Stable) (g : LevelGroup p 0 N)
    (φ : T.base.functionField →ₐ[K] CuspLevel K N)
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ genericPointMap T =
      IgusaTameCusp.classifying ζ hζ T.tame) :
    Spec.map (CommRingCat.ofHom (φ.comp (T.tameFieldAction hs g).toAlgHom).toRingHom) ≫
      genericPointMap T = classifyFullLevel
        (changeMark (Matrix.SpecialLinearGroup.toGL g.2) (cuspMark K N ζ hζ T.tame)) := by
  let f := (componentIso T.tame T.fine T.point hs g.2).hom
  let a := (schemeIso T.tame T.fine (Matrix.SpecialLinearGroup.toGL g.2)).hom
  let t := T.base.fromSpecStalk (genericPoint T.base)
  let r := CommRingCat.ofHom φ.toRingHom
  have hf : f ≫ T.inclusion = T.inclusion ≫ a :=
    componentMap_over T.tame T.fine T.point hs g.2
  calc
    _ = Spec.map (f.functionFieldMap ≫ r) ≫ genericPointMap T := rfl
    _ = Spec.map r ≫ t ≫ f ≫ T.inclusion := by
      simp only [Spec.map_comp, genericPointMap, t, Category.assoc,
        Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc]
    _ = (Spec.map r ≫ genericPointMap T) ≫ a := by
      rw [hf]
      simp only [t, genericPointMap, Category.assoc]
    _ = _ := by
      rw [hφ]
      exact (classify_changeMark T.tame T.fine _ _).symm

/-- The basis vectors of a translated marking are the columns of the acting matrix. -/
def firstColumn (g : LevelGroup p 0 N) : ZMod N × ZMod N :=
  ((g.2 : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0, (g.2 : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0)

def secondColumn (g : LevelGroup p 0 N) : ZMod N × ZMod N :=
  ((g.2 : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 1, (g.2 : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 1)

omit [NeZero N] in
private theorem apply_first (g : LevelGroup p 0 N) :
    ((zmodProdMulAutEquiv N (Matrix.SpecialLinearGroup.toGL g.2))
      (Multiplicative.ofAdd (1, 0))).toAdd = firstColumn g := by
  rw [zmodProdMulAutEquiv_apply]
  simp [firstColumn]

omit [NeZero N] in
private theorem apply_second (g : LevelGroup p 0 N) :
    ((zmodProdMulAutEquiv N (Matrix.SpecialLinearGroup.toGL g.2))
      (Multiplicative.ofAdd (0, 1))).toAdd = secondColumn g := by
  rw [zmodProdMulAutEquiv_apply]
  simp [secondColumn]

/-- At the Tate branch, the translate of the actual generic ratio has the marked coordinates
of the two corresponding columns. -/
theorem ratio_apply_tate_marking (hlevel : 4 ≤ N) (hs : T.Stable) (g : LevelGroup p 0 N)
    (φ : T.base.functionField →ₐ[K] CuspLevel K N)
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ genericPointMap T =
      IgusaTameCusp.classifying ζ hζ T.tame) :
    φ (T.tameFieldAction hs g (ratio T)) =
    markedXRatio (cuspAffineMark K N ζ hζ (firstColumn g))
      (cuspAffineMark K N ζ hζ (secondColumn g)) := by
  let α := changeMark (Matrix.SpecialLinearGroup.toGL g.2) (cuspMark K N ζ hζ T.tame)
  let ψ := φ.comp (T.tameFieldAction hs g).toAlgHom
  have hc : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ genericPointMap T = classifyFullLevel α :=
    classify_translate ζ hζ T hs g φ hφ
  have hb : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ genericBaseMap T =
      extBase ≫ cuspBase K := by
    rw [← Category.assoc, hc, classifyFullLevel_comp_structure T.tame T.fine]
  have hN : (N : CuspLevel K N) ≠ 0 := by
    rw [← map_natCast (algebraMap K (CuspLevel K N))]
    exact (_root_.map_ne_zero (algebraMap K (CuspLevel K N))).mpr T.tame
  have H := ratio_apply T hlevel ψ.toRingHom α hN hb hc
  change _ = markedXRatio (basisPoint (changeMark _ _) (1, 0))
    (basisPoint (changeMark _ _) (0, 1)) at H
  rw [basisPoint_changeMark, basisPoint_changeMark, apply_first, apply_second] at H
  exact H

omit [NeZero N] in
/-- A column of the determinant-one change of marking is nonzero. -/
theorem secondColumn_ne_zero (hlevel : 4 ≤ N) (g : LevelGroup p 0 N) :
    secondColumn g ≠ 0 := by
  let : Fact (1 < N) := ⟨by omega⟩
  let A : ZMod N × ZMod N ≃+ ZMod N × ZMod N :=
    (zmodProdMulAutEquiv N (Matrix.SpecialLinearGroup.toGL g.2)).toAdditive
  have h : A (0, 1) = secondColumn g := apply_second g
  rw [← h]
  exact (map_ne_zero_iff A A.injective).mpr (by simp)

/-- The value at the translated Tate branch is the quotient of the Tate series
evaluated at the two unit representatives, and at the square of the first unit. -/
theorem ratio_apply_tate (hlevel : 4 ≤ N) (hs : T.Stable) (g : LevelGroup p 0 N)
    (φ : T.base.functionField →ₐ[K] CuspLevel K N)
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ genericPointMap T =
      IgusaTameCusp.classifying ζ hζ T.tame) :
    let q := tatePeriod K N
    let u := tateVectorUnit ζ (firstColumn g)
    let v := tateVectorUnit ζ (secondColumn g)
    φ (T.tameFieldAction hs g (ratio T)) =
      (tateUniformizationX q u - tateUniformizationX q v) /
        (tateUniformizationX q u - tateUniformizationX q (u ^ 2)) := by
  let A : ZMod N × ZMod N ≃+ ZMod N × ZMod N :=
    (zmodProdMulAutEquiv N (Matrix.SpecialLinearGroup.toGL g.2)).toAdditive
  have hfirst : A (1, 0) = firstColumn g := apply_first g
  let : Fact (1 < N) := ⟨by omega⟩
  have hv₁ : ((1, 0) : ZMod N × ZMod N) ≠ 0 := by simp
  have hv₃ : ((2, 0) : ZMod N × ZMod N) ≠ 0 := by
    have h : (2 : ZMod N) ≠ 0 := by
      intro h
      exact (by omega : ¬ N ≤ 2) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 N).mp h))
    simpa using h
  have h₁ : firstColumn g ≠ 0 := by rw [← hfirst]; exact (map_ne_zero_iff A A.injective).mpr hv₁
  have h₂ : secondColumn g ≠ 0 := secondColumn_ne_zero hlevel g
  have hd : firstColumn g + firstColumn g ≠ 0 := by
    rw [← hfirst, ← A.map_add, show ((1, 0) : ZMod N × ZMod N) + (1, 0) = (2, 0) by
      simp [one_add_one_eq_two]]
    exact (map_ne_zero_iff A A.injective).mpr hv₃
  dsimp only
  rw [ratio_apply_tate_marking ζ hζ T hlevel hs g φ hφ, markedXRatio,
    affineX_cuspAffineMark ζ hζ h₁, affineX_cuspAffineMark ζ hζ h₂,
    affineX_cuspAffineMark_double ζ hζ hd]

/-- The positive first cusp coordinate is bounded by the local pole budget. The
root-of-unity condition is needed only when the second coordinate is zero. -/
theorem norm_ratio_tate_le_of_positive_first (hlevel : 4 ≤ N) (hs : T.Stable)
    (g : LevelGroup p 0 N)
    (φ : T.base.functionField →ₐ[K] CuspLevel K N)
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ genericPointMap T =
      IgusaTameCusp.classifying ζ hζ T.tame)
    (ha : 0 < (firstColumn g).2.val) (haN : 2 * (firstColumn g).2.val < N)
    (hodd : N % 2 = 1) (hthree : N % 3 ≠ 0)
    (hv : (secondColumn g).2.val = 0 →
      ‖1 - (tateVectorUnit ζ (secondColumn g) : CuspLevel K N)‖ = 1) :
    ‖φ (T.tameFieldAction hs g (ratio T))‖ ≤
      ((tateRadius K N) ^ (cuspPoleBound N (firstColumn g).2.val (secondColumn g).2.val))⁻¹ := by
  rw [ratio_apply_tate ζ hζ T hlevel hs g φ hφ]
  exact norm_tateMarkedRatio_le _ _ _ (tateRadius_pos K N) (tateRadius_lt_one K N)
    ha haN (ZMod.val_lt _) hodd hthree (norm_tatePeriod K N)
    (norm_tateVectorUnit ζ _) (norm_tateVectorUnit ζ _) hv

#print axioms ratio_apply_tate
#print axioms norm_ratio_tate_le_of_positive_first

end

end IgusaPrimeRatio
