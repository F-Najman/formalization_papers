import IgusaTameCuspInertia
import IgusaModularJCusps
import TauCeti.RingTheory.LaurentSeries.Level.Valuation
import TauCeti.RingTheory.Valuation.Discrete.Normalize

/-! # The j-value on the actual punctured Tate branch -/

open AlgebraicGeometry CategoryTheory IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve IgusaPrincipalMass IgusaFullLevelUniversal IgusaTameCuspInertia
open scoped LaurentSeries PowerSeries WithZero NNReal

namespace IgusaTameCusp

noncomputable section

variable (K : Type) [Field K]

private abbrev F := K⸨X⸩

local instance baseRankOne : (Valued.v : Valuation (F K) ℤᵐ⁰).RankOne := IgusaTameCuspInertia.laurentRankOne K
local instance baseNormedField : NormedField (F K) := IgusaTameCuspInertia.laurentNormedField K
local instance baseNontriviallyNormedField : NontriviallyNormedField (F K) := IgusaTameCuspInertia.laurentNontriviallyNormedField K

private abbrev baseValuation : Valuation (F K) ℤᵐ⁰ := Valued.v

/-- The j-invariant of the unramified Tate equation has a simple pole. -/
theorem valuation_tate_j : baseValuation K (cuspEquation K).j = WithZero.exp 1 := by
  let c := WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num)
  have hc : Function.Injective c :=
    (WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).injective
  apply hc
  apply NNReal.coe_injective
  have H := norm_tateCurveAt_j (cuspPeriod K) (cuspPeriod_norm_lt_one K)
  rw [cuspPeriod_norm, inv_inv] at H
  have hj : ‖(cuspEquation K).j‖ = (c (baseValuation K (cuspEquation K).j) : ℝ) := by
    rw [Valued.toNormedField.norm_def]
    change ((((WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num))
      (MonoidWithZeroHom.ValueGroup₀.embedding ((baseValuation K).restrict (cuspEquation K).j)))
      : ℝ≥0) : ℝ) = _
    rw [Valuation.embedding_restrict]
  rw [hj] at H
  rw [H]
  simp [c, WithZeroMulInt.toNNReal_neg_apply (by norm_num : (2 : ℝ≥0) ≠ 0)
    WithZero.exp_ne_zero, WithZero.log_exp]

variable (N : ℕ) [NeZero N]
local instance : Field (CuspLevel K N) :=
  TauCeti.LaurentSeries.Level.instField K ⟨N, NeZero.pos N⟩
local instance : Algebra (F K) (CuspLevel K N) :=
  TauCeti.LaurentSeries.Level.instAlgebraLaurentSeries K ⟨N, NeZero.pos N⟩

abbrev levelValuation : Valuation (CuspLevel K N) ℤᵐ⁰ :=
  TauCeti.LaurentSeries.Level.valuation K ⟨N, NeZero.pos N⟩

/-- The j-invariant of the ramified Tate equation has order −N on the punctured level disk. -/
theorem ord_tate_j :
    (levelValuation K N).ord ((cuspEquation K).baseChange (CuspLevel K N)).j = -(N : ℤ) := by
  have hj := WeierstrassCurve.map_j (cuspEquation K) (algebraMap (F K) (CuspLevel K N))
  change ((cuspEquation K).baseChange (CuspLevel K N)).j = _ at hj
  rw [hj, Valuation.ord_def]
  change -WithZero.log (levelValuation K N (algebraMap (F K) (CuspLevel K N) (cuspEquation K).j)) = _
  have H := TauCeti.LaurentSeries.Level.valuation_algebraMap K ⟨N, NeZero.pos N⟩ (cuspEquation K).j
  change levelValuation K N (algebraMap (F K) (CuspLevel K N) (cuspEquation K).j) =
    (baseValuation K (cuspEquation K).j) ^ N at H
  rw [H, valuation_tate_j, ← WithZero.exp_nsmul, WithZero.log_exp]
  simp

variable {K N}
variable (ζ : rootsOfUnity N K) (hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N)
    (hN : (N : K) ≠ 0)

abbrev classifying : Spec (.of (CuspLevel K N)) ⟶ fullLevelScheme K N :=
  classifyFullLevel (cuspMark K N ζ hζ hN)

/-- The section j of the actual fine modular family pulls back along the punctured
Tate branch to the j-invariant of its Weierstrass equation. -/
theorem classifying_appTop_j (hlevel : 3 ≤ N) :
    (Scheme.ΓSpecIso (.of (CuspLevel K N))).hom ((classifying ζ hζ hN).appTop
      (universalFamily K N hN hlevel).curve.j) =
        ((cuspEquation K).baseChange (CuspLevel K N)).j := by
  let U := universalFamily K N hN hlevel
  let W := (cuspEquation K).baseChange (CuspLevel K N)
  let α := cuspMark K N ζ hζ hN
  obtain ⟨f, ⟨hf, -⟩, _⟩ := existsUnique_universalFamily K N hN hlevel α
  have H : f.base.appTop U.curve.j = W.toEllipticCurveGeom.j :=
    EllipticCurveGeom.appTop_j_of_isPullback f.isPullback f.zero_total
  calc
    _ = (Scheme.ΓSpecIso (.of (CuspLevel K N))).hom (f.base.appTop U.curve.j) := by
      exact congrArg (fun (t : Spec (.of (CuspLevel K N)) ⟶ fullLevelScheme K N) =>
        (Scheme.ΓSpecIso (.of (CuspLevel K N))).hom (t.appTop U.curve.j)) hf.symm
    _ = _ := by
      rw [H, WeierstrassCurve.j_toEllipticCurveGeom, Iso.inv_hom_id_apply]

#print axioms valuation_tate_j
#print axioms ord_tate_j
#print axioms classifying_appTop_j

end

end IgusaTameCusp
