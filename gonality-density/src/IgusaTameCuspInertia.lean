import IgusaTameCuspInertiaField
import IgusaTameCuspInertiaTorsion
import TauCeti.RingTheory.LaurentSeries.Level.Kummer
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! # Tame cusp inertia on the actual full-level modular scheme -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve WeierstrassCurve.Affine IgusaPrincipalMass IgusaTameAction
open HahnSeries
open scoped MatrixGroups PowerSeries LaurentSeries NNReal WithZero

namespace IgusaTameCuspInertia

noncomputable section

attribute [local instance] Classical.decEq

variable (K : Type) [Field K]

private abbrev F := K⸨X⸩

local instance laurentRankOne : (Valued.v : Valuation (F K) ℤᵐ⁰).RankOne where
  hom' := (WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    have h : Valued.v ((PowerSeries.X : K⟦X⟧) : F K) = WithZero.exp (-1 : ℤ) := by
      simpa using LaurentSeries.valuation_X_pow K 1
    exact ⟨_, by rw [h]; exact WithZero.exp_ne_zero, by rw [h]; simp⟩

local instance laurentNormedField : NormedField (F K) := Valued.toNormedField _ ℤᵐ⁰

/-- Underlying period of the Tate curve at the punctured Laurent disc. -/
def cuspPeriod : (F K)ˣ := Units.mk0 (single 1 1) (HahnSeries.single_ne_zero one_ne_zero)

theorem cuspPeriod_norm : ‖(cuspPeriod K : F K)‖ = (2 : ℝ)⁻¹ := by
  have hv : Valued.v ((PowerSeries.X : K⟦X⟧) : F K) = WithZero.exp (-1 : ℤ) := by
    simpa using LaurentSeries.valuation_X_pow K 1
  change ‖(single 1 1 : F K)‖ = _
  rw [← HahnSeries.ofPowerSeries_X]
  rw [Valued.toNormedField.norm_def]
  change (((WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num))
    (MonoidWithZeroHom.ValueGroup₀.embedding ((Valued.v : Valuation (F K) ℤᵐ⁰).restrict
      ((PowerSeries.X : K⟦X⟧) : F K))) : ℝ≥0) : ℝ) = _
  rw [Valuation.embedding_restrict, hv,
    WithZeroMulInt.toNNReal_neg_apply (by norm_num : (2 : ℝ≥0) ≠ 0)
      WithZero.exp_ne_zero, WithZero.log_exp, zpow_neg_one]
  simp

theorem cuspPeriod_norm_lt_one : ‖(cuspPeriod K : F K)‖ < 1 := by
  rw [cuspPeriod_norm]
  norm_num

local instance laurentNontriviallyNormedField : NontriviallyNormedField (F K) :=
  .ofNormNeOne ⟨cuspPeriod K, (cuspPeriod K).ne_zero, (cuspPeriod_norm_lt_one K).ne⟩

/-- The actual smooth Tate equation over the punctured Laurent disc. -/
abbrev cuspEquation := tateCurveAt (cuspPeriod K) (cuspPeriod_norm_lt_one K)

abbrev cuspBase : Spec (.of (F K)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (F K)))

variable (N : ℕ) [NeZero N]

abbrev CuspLevel := TauCeti.LaurentSeries.Level K ⟨N, NeZero.pos N⟩

local instance levelField : Field (CuspLevel K N) :=
  TauCeti.LaurentSeries.Level.instField K ⟨N, NeZero.pos N⟩

local instance levelAlgebra : Algebra (F K) (CuspLevel K N) :=
  TauCeti.LaurentSeries.Level.instAlgebraLaurentSeries K ⟨N, NeZero.pos N⟩

local instance levelConstantAlgebra : Algebra K (CuspLevel K N) :=
  TauCeti.LaurentSeries.Level.instAlgebra K ⟨N, NeZero.pos N⟩

local instance levelFinite : Module.Finite (F K) (CuspLevel K N) :=
  TauCeti.LaurentSeries.Level.moduleFinite K ⟨N, NeZero.pos N⟩

local instance levelAlgebraic : Algebra.IsAlgebraic (F K) (CuspLevel K N) :=
  Algebra.IsAlgebraic.of_finite _ _

local instance levelNormedField : NormedField (CuspLevel K N) :=
  spectralNorm.normedField (F K) (CuspLevel K N)

local instance levelNormedAlgebra : NormedAlgebra (F K) (CuspLevel K N) :=
  spectralNorm.normedAlgebra (F K) (CuspLevel K N)

local instance levelComplete : CompleteSpace (CuspLevel K N) :=
  FiniteDimensional.completeSpace (F K) (CuspLevel K N)

local instance levelUltrametric : IsUltrametricDist (CuspLevel K N) :=
  .of_normedAlgebra (F K)

/-- The root of the Laurent period in the ramified level. -/
def cuspPeriodRoot : (CuspLevel K N)ˣ :=
  Units.mk0 (TauCeti.LaurentSeries.Level.parameter K ⟨N, NeZero.pos N⟩) (by
    intro he
    have H := congrArg (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K ⟨N, NeZero.pos N⟩) he
    have hh : (single 1 1 : F K) = 0 :=
      (TauCeti.LaurentSeries.Level.ringEquiv_parameter K ⟨N, NeZero.pos N⟩).symm.trans
        (H.trans (map_zero _))
    exact (HahnSeries.single_ne_zero (one_ne_zero : (1 : K) ≠ 0)) hh)

theorem cuspPeriodRoot_pow : cuspPeriodRoot K N ^ N =
    Units.map (algebraMap (F K) (CuspLevel K N) : F K →* CuspLevel K N) (cuspPeriod K) := by
  apply Units.ext
  change TauCeti.LaurentSeries.Level.parameter K ⟨N, NeZero.pos N⟩ ^ N =
    algebraMap (F K) (CuspLevel K N) (single 1 1)
  exact TauCeti.LaurentSeries.Level.parameter_pow K ⟨N, NeZero.pos N⟩

variable (ζ : rootsOfUnity N K)

abbrev cuspRootOfUnityBase : (F K)ˣ :=
  Units.map (algebraMap K (F K) : K →* F K) (ζ : Kˣ)

abbrev cuspRootOfUnity : (CuspLevel K N)ˣ :=
  Units.map (algebraMap (F K) (CuspLevel K N) : F K →* CuspLevel K N)
    (cuspRootOfUnityBase K N ζ)

private theorem cuspRootOfUnity_primitive (hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N) :
    IsPrimitiveRoot (cuspRootOfUnity K N ζ) N := by
  apply IsPrimitiveRoot.coe_units_iff.mp
  exact (hζ.map_of_injective (algebraMap K (F K)).injective).map_of_injective
    (algebraMap (F K) (CuspLevel K N)).injective

private abbrev cuspKummer : CuspLevel K N ≃ₐ[F K] CuspLevel K N :=
  TauCeti.LaurentSeries.Level.kummer K ⟨N, NeZero.pos N⟩ ζ

private theorem cuspPeriodRoot_kummer :
    Units.map ((cuspKummer K N ζ).toAlgHom : CuspLevel K N →* CuspLevel K N)
      (cuspPeriodRoot K N) = cuspRootOfUnity K N ζ * cuspPeriodRoot K N := by
  apply Units.ext
  change cuspKummer K N ζ (TauCeti.LaurentSeries.Level.parameter K ⟨N, NeZero.pos N⟩) =
    algebraMap (F K) (CuspLevel K N) (algebraMap K (F K) ((ζ : Kˣ) : K)) *
      TauCeti.LaurentSeries.Level.parameter K ⟨N, NeZero.pos N⟩
  exact @TauCeti.LaurentSeries.Level.kummer_parameter K _ ⟨N, NeZero.pos N⟩ ζ

private theorem cuspKummer_continuous : Continuous (cuspKummer K N ζ).toAlgHom :=
  (AddMonoidHomClass.isometry_of_norm (cuspKummer K N ζ).toAlgHom fun x ↦ by
    rw [NormedAlgebra.norm_eq_spectralNorm (F K), NormedAlgebra.norm_eq_spectralNorm (F K)]
    exact (spectralNorm_eq_of_equiv (cuspKummer K N ζ) x).symm).continuous

variable (hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N)

abbrev cuspAffineMark :=
  tateAffineMark (cuspPeriod K) (cuspPeriod_norm_lt_one K) N
    (cuspRootOfUnity_primitive K N ζ hζ) (cuspPeriodRoot K N) (cuspPeriodRoot_pow K N)

/-- The primitive-root Tate point over the original Laurent field. -/
def cuspBaseFirstPoint : (cuspEquation K).toAffine.Point :=
  tateUniformization (cuspPeriod K) (cuspPeriod_norm_lt_one K)
    (QuotientGroup.mk (cuspRootOfUnityBase K N ζ))

/-- The first coordinate of the affine marking is the primitive-root Tate point,
which is already defined over the base Laurent field. -/
theorem cuspAffineMark_first :
    cuspAffineMark K N ζ hζ (1, 0) =
      Point.mapAlong (algebraMap (F K) (CuspLevel K N))
        (algebraMap (F K) (CuspLevel K N)).injective
        (tateUniformization (cuspPeriod K) (cuspPeriod_norm_lt_one K)
          (QuotientGroup.mk (cuspRootOfUnityBase K N ζ))) := by
  rw [cuspAffineMark, tateAffineMark_first, tateUnitHom_ofMul,
    ← tateUniformizationBaseChange_tateParameterBaseChange, tateParameterBaseChange_mk]

include hζ in
/-- The primitive-root point on the base Laurent field has exact order N. -/
theorem cuspBaseFirstPoint_order :
    addOrderOf (cuspBaseFirstPoint K N ζ) = N := by
  have hc := cuspAffineMark_first K N ζ hζ
  have hφ := tateAffineMark_injective (cuspPeriod K) (cuspPeriod_norm_lt_one K) N
    (cuspRootOfUnity_primitive K N ζ hζ) (cuspPeriodRoot K N) (cuspPeriodRoot_pow K N)
  let f : ZMod N →+ ZMod N × ZMod N := AddMonoidHom.inl (ZMod N) (ZMod N)
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  let e := Point.map (W' := (cuspEquation K).toAffine) (Algebra.ofId (F K) (CuspLevel K N))
  have he : Function.Injective e := Point.map_injective _
  have heP : e (cuspBaseFirstPoint K N ζ) = cuspAffineMark K N ζ hζ (1, 0) :=
    (Point.mapAlong_eq_map (cuspBaseFirstPoint K N ζ)).symm.trans hc.symm
  calc
    _ = addOrderOf (e (cuspBaseFirstPoint K N ζ)) := (addOrderOf_injective e he _).symm
    _ = addOrderOf (cuspAffineMark K N ζ hζ (1, 0)) := congrArg addOrderOf heP
    _ = addOrderOf (f 1) := addOrderOf_injective (cuspAffineMark K N ζ hζ) hφ _
    _ = N := (addOrderOf_injective f hf 1).trans (ZMod.addOrderOf_one N)

variable (hN : (N : K) ≠ 0)

include hN in
private theorem levelNatCast_ne_zero : (N : CuspLevel K N) ≠ 0 := by
  rw [← map_natCast (algebraMap K (CuspLevel K N))]
  exact (_root_.map_ne_zero (algebraMap K (CuspLevel K N))).mpr hN

/-- The full Drinfeld marking on the split Tate curve over the Laurent Kummer level. -/
def cuspMark : affineMarkingType (L := CuspLevel K N) (N := N) (cuspEquation K) (cuspBase K) :=
  affineMarking (cuspEquation K) (cuspBase K) (levelNatCast_ne_zero K N hN)
    (cuspAffineMark K N ζ hζ) (tateAffineMark_injective ..)

/-- The first vector of the actual Drinfeld marking is the base change of the
primitive-root point on the original Tate curve. -/
theorem cuspMark_first :
    let E := extensionModel (L := CuspLevel K N) (cuspEquation K) (cuspBase K)
    let e := ((cuspEquation K).baseChange (CuspLevel K N)).toEllipticCurveGeomPointsMulEquiv
    (e ((ModuliProblem.gammaEquiv E (cuspMark K N ζ hζ hN)).val
      (Multiplicative.ofAdd (1, 0)))).toAdd =
      Point.mapAlong (algebraMap (F K) (CuspLevel K N))
        (algebraMap (F K) (CuspLevel K N)).injective (cuspBaseFirstPoint K N ζ) :=
  (affineMarking_value (cuspEquation K) (cuspBase K) (levelNatCast_ne_zero K N hN)
    (cuspAffineMark K N ζ hζ) (tateAffineMark_injective ..) (1, 0)).trans
    (cuspAffineMark_first K N ζ hζ)

/-- The actual scheme point of the smooth full-level modular curve classifying the cusp marking. -/
def cuspMarkPoint : fullLevelScheme K N :=
  (classifyFullLevel (X := extensionModel (cuspEquation K) (cuspBase K)) (cuspMark K N ζ hζ hN) :
    Spec (.of (CuspLevel K N)) ⟶ fullLevelScheme K N) (closedPoint (CuspLevel K N))

/-- The standard upper transvection on the Tate classifying morphism is induced by
the Kummer automorphism of the punctured level disk. -/
theorem cuspMark_classify_comp_upper_one (hlevel : 3 ≤ N) :
    classifyFullLevel (cuspMark K N ζ hζ hN) ≫
      (schemeIso hN hlevel (upperUnipotent (1 : ZMod N))).hom =
      autBase (TauCeti.LaurentSeries.Level.kummer K ⟨N, NeZero.pos N⟩ ζ).toAlgHom ≫
        classifyFullLevel (cuspMark K N ζ hζ hN) := by
  apply classifyFullLevel_comp_schemeIso_of_marking_transport
    (W := cuspEquation K) (b := cuspBase K)
  apply affineMarking_transport_upper
  intro a b
  rw [_root_.one_mul]
  exact tateAffineMark_map (cuspPeriod K) (cuspPeriod_norm_lt_one K) N
    (cuspRootOfUnity_primitive K N ζ hζ) (cuspPeriodRoot K N) (cuspPeriodRoot_pow K N)
    (cuspKummer K N ζ).toAlgHom (cuspKummer_continuous K N ζ)
    ((cuspKummer K N ζ).commutes (cuspRootOfUnityBase K N ζ : F K))
    (cuspPeriodRoot_kummer K N ζ) a b

/-- The standard upper transvection at coefficient one fixes the cusp's marked scheme point. -/
theorem cuspMarkPoint_fixed_upper_one (hlevel : 3 ≤ N) :
    (schemeIso hN hlevel (upperUnipotent (1 : ZMod N))).hom (cuspMarkPoint K N ζ hζ hN) =
      cuspMarkPoint K N ζ hζ hN := by
  have H := congrArg (fun f : Spec (.of (CuspLevel K N)) ⟶ fullLevelScheme K N =>
    f (closedPoint (CuspLevel K N))) (cuspMark_classify_comp_upper_one K N ζ hζ hN hlevel)
  change _ = classifyFullLevel (cuspMark K N ζ hζ hN)
    (autBase (cuspKummer K N ζ).toAlgHom (closedPoint (CuspLevel K N))) at H
  rwa [Subsingleton.elim (autBase (cuspKummer K N ζ).toAlgHom (closedPoint (CuspLevel K N)))
    (closedPoint (CuspLevel K N))] at H

omit [NeZero N] in
private theorem upperUnipotent_natCast (n : ℕ) :
    upperUnipotent (n : ZMod N) = upperUnipotent (1 : ZMod N) ^ n := by
  induction n with
  | zero =>
    simp [upperUnipotent, Matrix.SpecialLinearGroup.transvection_coeff_zero]
  | succ n ih =>
    rw [Nat.cast_succ, upperUnipotent, Matrix.SpecialLinearGroup.transvection_add, map_mul, pow_succ]
    exact congrArg (· * upperUnipotent (1 : ZMod N)) ih

/-- The entire standard upper unipotent subgroup fixes the actual scheme point of
the Tate marking. In particular it stabilizes its connected component. -/
theorem cuspMarkPoint_fixed_upper (hlevel : 3 ≤ N) (r : ZMod N) :
    (schemeIso hN hlevel (upperUnipotent r)).hom (cuspMarkPoint K N ζ hζ hN) =
      cuspMarkPoint K N ζ hζ hN := by
  let x := cuspMarkPoint K N ζ hζ hN
  have one := cuspMarkPoint_fixed_upper_one K N ζ hζ hN hlevel
  have pow_fix (m : ℕ) : (schemeIso hN hlevel (upperUnipotent (1 : ZMod N) ^ m)).hom x = x := by
    induction m with
    | zero =>
      rw [pow_zero, schemeIso_one]
      rfl
    | succ m hm =>
      rw [pow_succ, schemeIso_mul, Scheme.Hom.comp_apply, hm]
      exact one
  rw [← ZMod.natCast_zmod_val r, upperUnipotent_natCast]
  exact pow_fix r.val

#print axioms cuspBaseFirstPoint_order
#print axioms cuspMark_first
#print axioms cuspAffineMark_first
#print axioms cuspMarkPoint_fixed_upper

end

end IgusaTameCuspInertia
