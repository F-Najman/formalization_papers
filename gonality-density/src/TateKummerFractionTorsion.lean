import TateKummerTorsionPowerSeries
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Rational torsion over the fraction field of the Kummer power series disk
-/

open TauCeti Polynomial Function WeierstrassCurve WeierstrassCurve.Affine
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry EllipticCurveGeom
open scoped PowerSeries LaurentSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

variable {R F : Type} [CommRing R] [IsDomain R] [Field F]

local instance : NormedField F⸨X⸩ := tateLaurentNormedField F

local notation "A" => R⟦X⟧
local notation "K" => FractionRing R⟦X⟧
local notation "L" => F⸨X⸩

omit [IsDomain R] in
private theorem tateKummerPowerSeries_injective (f : R →+* F) (hf : Injective f) :
    Injective (tatePowerSeriesLaurentRingHom f) := by
  exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)).comp (PowerSeries.map_injective f hf)

/-- The embedding of the actual Kummer fraction field in the complete Laurent field. -/
def tateKummerFractionLaurentRingHom (f : R →+* F) (hf : Injective f) : K →+* L :=
  IsFractionRing.lift (tateKummerPowerSeries_injective f hf)

@[simp] theorem tateKummerFractionLaurentRingHom_algebraMap (f : R →+* F) (hf : Injective f)
    (x : A) : tateKummerFractionLaurentRingHom f hf (algebraMap A K x) =
      tatePowerSeriesLaurentRingHom f x :=
  IsFractionRing.lift_algebraMap (tateKummerPowerSeries_injective f hf) x

variable (R)

/-- The actual punctured disk is mapped into the Kummer fraction field by (q mapsto t^N). -/
def tateKummerPuncturedFractionRingHom (N : ℕ) (hN : N ≠ 0) : PuncturedTateDisk R →+* K :=
  IsLocalization.Away.lift (PowerSeries.X : A)
    (g := (algebraMap A K).comp (PowerSeries.expand N hN).toRingHom) (by
      change IsUnit (algebraMap A K (PowerSeries.expand N hN PowerSeries.X))
      rw [PowerSeries.expand_X]
      apply isUnit_iff_ne_zero.mpr
      simpa only [map_zero] using
        ((IsFractionRing.injective A K).ne (pow_ne_zero N PowerSeries.X_ne_zero)))

/-- The actual elliptic Tate equation over the fraction field after the Kummer base change. -/
abbrev tateKummerFractionCurve (N : ℕ) (hN : N ≠ 0) : WeierstrassCurve K :=
  (puncturedTateCurve R).map (tateKummerPuncturedFractionRingHom R N hN)

instance (N : ℕ) (hN : N ≠ 0) : (tateKummerFractionCurve R N hN).IsElliptic := inferInstance

theorem tateKummerFractionCurve_eq_formal_baseChange (N : ℕ) (hN : N ≠ 0) :
    tateKummerFractionCurve R N hN = (tateKummerFormalCurve R N hN).baseChange K := by
  change (puncturedTateCurve R).map (tateKummerPuncturedFractionRingHom R N hN) =
    (tateKummerFormalCurve R N hN).map (algebraMap A K)
  rw [tateKummerFormalCurve,
    WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  apply RingHom.ext
  intro x
  change tateKummerPuncturedFractionRingHom R N hN
    (algebraMap A (PuncturedTateDisk R) (PowerSeries.map (Int.castRingHom R) x)) = _
  exact IsLocalization.Away.lift_eq (PowerSeries.X : A) _ _

variable {R}

private theorem tateKummerFractionLaurentRingHom_comp_punctured (f : R →+* F)
    (hf : Injective f) (N : ℕ) (hN : N ≠ 0) :
    (tateKummerFractionLaurentRingHom f hf).comp (tateKummerPuncturedFractionRingHom R N hN) =
      tateKummerPuncturedLaurentRingHom F f N hN := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : A))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, tateKummerPuncturedFractionRingHom,
    tateKummerPuncturedLaurentRingHom, IsLocalization.Away.lift_eq,
    tateKummerFractionLaurentRingHom_algebraMap, tateKummerLaurentRingHom]

theorem tateKummerFractionCurve_map_toLaurent (f : R →+* F) (hf : Injective f)
    (N : ℕ) (hN : N ≠ 0) :
    (tateKummerFractionCurve R N hN).map (tateKummerFractionLaurentRingHom f hf) =
      tateCurveAt (tateLaurentUniformizer F ^ N) (norm_tateLaurentUniformizer_pow_lt_one F N hN) := by
  rw [tateKummerFractionCurve, WeierstrassCurve.map_map,
    tateKummerFractionLaurentRingHom_comp_punctured,
    puncturedTateCurve_map_tateKummerPuncturedLaurentRingHom]

omit [IsDomain R] in
set_option backward.isDefEq.respectTransparency false in
private theorem tateKummerFractionTorsion_coordinates (f : R →+* F) (hf : Injective f)
    (N : ℕ) [NeZero N] (hN : IsUnit (N : R))
    (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) [DecidableEq L]
    (W : WeierstrassCurve L) [W.IsElliptic]
    (hW : W = tateCurveAt (tateLaurentUniformizer F ^ N)
      (norm_tateLaurentUniformizer_pow_lt_one F N (NeZero.ne N)))
    (P : W.toAffine.Point) (hP : N • P = 0) (hP₀ : P ≠ 0) :
    ∃ x y : A, ∃ h : W.toAffine.Nonsingular (tatePowerSeriesLaurentRingHom f x)
      (tatePowerSeriesLaurentRingHom f y),
        P = .some (tatePowerSeriesLaurentRingHom f x) (tatePowerSeriesLaurentRingHom f y) h := by
  subst W
  obtain ⟨x, y, _, h, hpoint⟩ := tateKummerFormalCurve_contains_nonzero_torsion f hf N hN ζ hζ P hP hP₀
  exact ⟨x, y, h, hpoint⟩

private theorem natCard_tate_torsion_self_of_kummer {L₀ : Type*}
    [NormedField L₀] [CompleteSpace L₀] [IsUltrametricDist L₀] [DecidableEq L₀]
    (q : L₀ˣ) (hq : ‖(q : L₀)‖ < 1) (N : ℕ) [NeZero N] {ζ : L₀}
    (hζ : IsPrimitiveRoot ζ N) (t : L₀ˣ) (ht : t ^ N = q)
    (W : WeierstrassCurve L₀) [W.IsElliptic] (hW : W = tateCurveAt q hq) :
    Nat.card (Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) = N ^ 2 := by
  subst W
  exact natCard_tate_torsion_of_kummer q hq N hζ t
    (by apply Units.ext; exact congrArg (fun x : L₀ˣ ↦ (x : L₀)) ht)

set_option backward.isDefEq.respectTransparency false in
/-- The actual Tate equation over the Kummer fraction field has all (N^2) torsion points
as soon as its coefficient ring contains a tame cyclotomic root. -/
theorem natCard_tateKummerFractionCurve_torsion (f : R →+* F) (hf : Injective f)
    (N : ℕ) [NeZero N] (hN : IsUnit (N : R)) (ζ : Rˣ)
    (hζ : (cyclotomic N R).IsRoot (ζ : R)) [DecidableEq K] :
    Nat.card (Submodule.torsionBy ℤ (tateKummerFractionCurve R N (NeZero.ne N)).toAffine.Point
      (N : ℤ)) = N ^ 2 := by
  classical
  let : Algebra K L := (tateKummerFractionLaurentRingHom f hf).toAlgebra
  let W := tateKummerFractionCurve R N (NeZero.ne N)
  let t := tateLaurentUniformizer F
  let q := t ^ N
  let hq := norm_tateLaurentUniformizer_pow_lt_one F N (NeZero.ne N)
  have hWL : W.baseChange L = tateCurveAt q hq := tateKummerFractionCurve_map_toLaurent f hf N (NeZero.ne N)
  let φ := Point.map (W' := W.toAffine) (Algebra.ofId K L)
  let φT := torsionByMap (N : ℤ) φ.toIntLinearMap
  have hLift : Surjective φT := by
    intro P
    by_cases hp : P.val = 0
    · refine ⟨0, Subtype.ext ?_⟩
      simp [φT, hp]
    · have hpN : N • P.val = 0 := by
        have hh := (Submodule.mem_torsionBy_iff _ _).mp P.property
        simpa only [natCast_zsmul] using hh
      obtain ⟨x, y, h, hP⟩ :=
        tateKummerFractionTorsion_coordinates f hf N hN ζ hζ (W.baseChange L) hWL P.val hpN hp
      let xK := algebraMap A K x
      let yK := algebraMap A K y
      have hx : (algebraMap K L) xK = tatePowerSeriesLaurentRingHom f x := by
        exact tateKummerFractionLaurentRingHom_algebraMap f hf x
      have hy : (algebraMap K L) yK = tatePowerSeriesLaurentRingHom f y := by
        exact tateKummerFractionLaurentRingHom_algebraMap f hf y
      have hK : W.toAffine.Nonsingular xK yK := by
        apply (W.toAffine.baseChange_nonsingular (f := Algebra.ofId K L)
          (Algebra.ofId K L).injective _ _).mp
        change (W.baseChange L).toAffine.Nonsingular ((algebraMap K L) xK) ((algebraMap K L) yK)
        rwa [hx, hy]
      let Q : W.toAffine.Point := .some xK yK hK
      have hφQ : φ Q = P.val := by
        rw [hP]
        change Point.map (W' := W.toAffine) (Algebra.ofId K L)
          (.some xK yK hK) = _
        rw [Point.map_some]
        simp [Algebra.ofId, hx, hy]
      have hQN : Q ∈ Submodule.torsionBy ℤ _ (N : ℤ) := by
        apply (Submodule.mem_torsionBy_iff _ _).mpr
        apply Point.map_injective (Algebra.ofId K L) (W' := W.toAffine)
        rw [map_zsmul, map_zero, hφQ]
        simpa only [natCast_zsmul] using hpN
      exact ⟨⟨Q, hQN⟩, Subtype.ext hφQ⟩
  have hInj : Injective φT := fun a b hab ↦ Subtype.ext
    (Point.map_injective (Algebra.ofId K L) (W' := W.toAffine) (congrArg Subtype.val hab))
  have hcard := Nat.card_congr (Equiv.ofBijective φT ⟨hInj, hLift⟩)
  refine hcard.trans ?_
  let g := (tatePowerSeriesLaurentRingHom f).comp PowerSeries.C
  have hnL : (N : L) ≠ 0 := (by simpa only [map_natCast] using hN.map g : IsUnit (N : L)).ne_zero
  let : NeZero (N : L) := ⟨hnL⟩
  have hc : IsPrimitiveRoot (g (ζ : R)) N := by
    apply isRoot_cyclotomic_iff.mp
    rw [← map_cyclotomic N g]
    exact hζ.map g
  exact natCard_tate_torsion_self_of_kummer q hq N hc t rfl (W.baseChange L) hWL

#print axioms tateKummerFractionCurve_eq_formal_baseChange
#print axioms tateKummerFractionCurve_map_toLaurent
#print axioms natCard_tateKummerFractionCurve_torsion

end
end NajmanSupersingular.YOneModel
