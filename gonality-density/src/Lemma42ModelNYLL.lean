import Nyll.AbelianVarieties.Reduction.NeronOggShafarevich
import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension

/-! # Good reduction of the specified abelian subvariety in NYLL

This companion uses NYLL's abelian scheme and Néron model interfaces. It checks
against the original Lean 4.36.0 dependency and its port to the paper's pinned
Lean toolchain.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_exists_isPullback_comp_eq_mul_eq_of_isPullback_of_comp_eq.DescB

namespace GoodReductionJacobian.RelativeGroupLaw

noncomputable section

universe u

set_option autoImplicit false

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {A J : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of K)} {j : J ⟶ Spec (CommRingCat.of K)}
  (LA : RelativeGroupLaw K a) (LJ : RelativeGroupLaw K j)
  (hcA : LA.IsCommutative) (hcJ : LJ.IsCommutative)
  (hA : AbelianSchemePropertyBundle K a) (hJ : AbelianSchemePropertyBundle K j)
  (i : SchemeHomOver a j) (hi : LA.IsHom LJ i) [IsClosedImmersion i.val]

include hcA hcJ hA hJ hi in
/-- An abelian subvariety inherits good reduction over a Henselian DVR. The map
on Tate modules is the injective map induced by the prescribed closed inclusion. -/
theorem hasGoodReduction_of_closedAbelianInclusion (hgood : LJ.HasGoodReduction R K) :
    LA.HasGoodReduction R K := by
  obtain ⟨W, _, _, _, hW⟩ :=
    ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring_with_hasExtension
      (L := AlgebraicClosure K) (ValuationRing.valuation R K)
  let := hW
  obtain ⟨p, hp, hpR, hJfixed⟩ :=
    (LJ.hasGoodReduction_iff_exists_unramified (R := R) W hcJ hJ).mp hgood
  let : Fact p.Prime := ⟨hp⟩
  let f := AlgPoints.postcomp (hc := hcA) (hc' := hcJ) i hi (AlgebraicClosure K)
  have hf : Function.Injective f := by
    intro x y heq
    apply AlgPoints.toPoint_injective
    apply Subtype.ext
    have h := congrArg (fun z : LJ.AlgPoints hcJ (AlgebraicClosure K) ↦
      (AlgPoints.toPoint z).val) heq
    change (AlgPoints.toPoint x).val ≫ i.val = (AlgPoints.toPoint y).val ≫ i.val at h
    exact (cancel_mono i.val).mp h
  have htate : Function.Injective (TateModule.map p f) := by
    intro x y h
    apply Subtype.ext
    funext n
    exact hf (congrArg (fun z : TateModule p (LJ.AlgPoints hcJ (AlgebraicClosure K)) ↦
      (z : ℕ → LJ.AlgPoints hcJ (AlgebraicClosure K)) n) h)
  apply LA.hasGoodReduction_of_inertiaSubgroupIn_le_primePowerTateKer W hcA hA p hpR
  intro σ hσ
  have hσJ := hJfixed hσ
  change TateModule.rep p (LJ.AlgPoints hcJ (AlgebraicClosure K)) _ σ = 1 at hσJ
  change TateModule.rep p (LA.AlgPoints hcA (AlgebraicClosure K)) _ σ = 1
  apply LinearMap.ext
  intro x
  apply htate
  rw [TateModule.map_rep p f σ σ (fun y ↦ AlgPoints.postcomp_map i hi σ.toAlgHom y), hσJ]
  rfl

#print axioms hasGoodReduction_of_closedAbelianInclusion

end
end GoodReductionJacobian.RelativeGroupLaw
