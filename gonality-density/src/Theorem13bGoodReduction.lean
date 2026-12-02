import Theorem13bClosedFibre
import Theorem13bDensity

/-! # The general subgroup density inequality from smooth reduction alone -/
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open SectionFive.GoodPrime
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N) (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
local notation "R" => DVR p
local notation "κ" => ResidueField (DVR p)
local notation "f" => arithmeticXGStructure N p G hg hl

private theorem field_comp_integral {X S : Scheme} (m : X ⟶ S) {k K : Type} [Field k] [Field K]
    (t : Spec (.of k) ⟶ S) (v : Spec (.of K) ⟶ Spec (.of k))
    [GeometricallyIntegral (pullback.snd m t)] : IsIntegral (pullback m (v ≫ t)) := by
  let e := pullbackLeftPullbackSndIso m t v
  have : IsIntegral (pullback (pullback.snd m t) v) :=
    pullback_of_geometrically (geometricallyIntegral_iff _ |>.mp ‹_›) K v
  exact IsIntegral.of_isIso e.hom

include hd in
/-- For the arithmetic modular quotient, geometric integrality of all fibres
follows from smoothness of its closed fibre. -/
theorem arithmeticXG_geometricallyIntegral [Smooth (pullback.snd f (Spec.algebraMap R κ))] :
    GeometricallyIntegral f := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ _
  let a := algebraMap R K
  change IsIntegral (pullback f (Spec.map (CommRingCat.ofHom a)))
  by_cases h : RingHom.ker a = ⊥
  · have hinj := (RingHom.injective_iff_ker_eq_bot a).mpr h
    let d : ℚ →+* K := IsFractionRing.lift hinj
    have H : d.comp (algebraMap R ℚ) = a := RingHom.ext (fun x ↦ IsFractionRing.lift_algebraMap hinj x)
    have hη := arithmeticXG_generic_geometricallyIntegral N p G hg hl hd
    let η := Spec.algebraMap R ℚ
    have : GeometricallyIntegral (pullback.snd f η) := by
      rw [← pullbackSymmetry_hom_comp_fst f η, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral]
      exact hη
    rw [← H, CommRingCat.ofHom_comp, Spec.map_comp]
    exact field_comp_integral f η (Spec.map (CommRingCat.ofHom d))
  · have hP : (RingHom.ker a).IsPrime := RingHom.ker_isPrime a
    have hm : RingHom.ker a = maximalIdeal R := IsLocalRing.eq_maximalIdeal (hP.isMaximal h)
    let d : κ →+* K := Ideal.Quotient.lift (maximalIdeal R) a (le_of_eq hm.symm)
    have H : d.comp (algebraMap R κ) = a := rfl
    have := arithmeticXG_closed_geometricallyIntegral N p G hg hl hd
    rw [← H, CommRingCat.ofHom_comp, Spec.map_comp]
    exact field_comp_integral f (Spec.algebraMap R κ) (Spec.map (CommRingCat.ofHom d))

include hd in
/-- The arithmetic quotient satisfies the paper's bound if it is smooth of
relative dimension one over the good-prime DVR. -/
theorem density_bound_of_arithmeticXG_smooth
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    [SmoothOfRelativeDimension 1 (arithmeticXGStructure N p G hg hl)]
    (d : ℕ) (hinf : (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Infinite) :
    ((p : ℚ)-1) * G.index / (12*((p : ℚ)+1)^2) ≤ (d : ℚ) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := arithmeticXG_geometricallyIntegral N p G hg hl hd
  exact density_bound_of_arithmeticXG_good N p G hl hg hs hd d hinf

#print axioms arithmeticXG_geometricallyIntegral
#print axioms density_bound_of_arithmeticXG_smooth
end
end Theorem13
