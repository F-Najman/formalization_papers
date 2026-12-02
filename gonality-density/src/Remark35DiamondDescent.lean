import Remark35DiamondQuotient
import Remark35RationalDiamondModel
import Remark35RationalUpper

/-! The fixed field of the diamond operators with label ±1 modulo 5 is rational over ℚ. -/
open TauCeti AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Remark35Rational Remark35Rational.PlaneCoordinates Remark35DiamondQuotient
open SectionFive CongruenceSubgroup Theorem12
open scoped IntermediateField MatrixGroups
namespace Remark35

noncomputable section
local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance : Algebra ℚ PlaneField := AdjoinRoot.instAlgebra polynomial
local instance : Algebra ℚ DiamondField := DiamondField.algebra'

/-- Rationality over ℚ of the named diamond quotient on its actual modular function field. -/
theorem diamond_quotient_rational : Nonempty (DiamondField ≃ₐ[ℚ] RatFunc ℚ) := by
  classical
  obtain ⟨f,φ,hbase,hcoeff,hgeneric⟩ := exists_generic_marking_embedding _ _
    model_marking_exactOrder (not_both_algebraic (r := r) (s := s) rfl rfl)
  let σ := modelDiamond6.restrictScalars ℚ
  have h6 : addOrderOf (6 • modelP) = 25 := by
    have hc : (addOrderOf modelP).Coprime 6 := by rw [modelP_order]; decide
    exact hc.addOrderOf_nsmul.trans modelP_order
  have hs := classifyingPoint_square_of_tateCoeffs σ modelP modelP_order h6 f hbase
    (hcoeff.trans modelP_coefficients.symm) (by
      dsimp only
      rw [modelP_coefficients, modelDiamond6_coefficients]
      rfl)
  have he := intertwines_of_generic_classifyingPoint φ σ f hgeneric hs
  let j : RatFunc ℚ →ₐ[ℚ] PlaneField := IsScalarTower.toAlgHom ℚ (RatFunc ℚ) PlaneField
  apply rational_of_equivariant_degree_five_model φ σ he j
  · exact (j.finrank_fieldRange (fun _ ↦ rfl)).trans planeField_degree
  · exact modelDiamond6.commutes
  · intro h
    apply modelDiamond6_ne_one
    ext x
    exact AlgEquiv.congr_fun h x

theorem diamond_quotient_degree : Module.finrank DiamondField F = 5 :=
  degree_eq_five_of_rational diamond_quotient_rational

/-- A single diamond-invariant rational function at level 25 supplies the pencil at
every higher level by pullback along the forgetful map. -/
theorem diamond_pencil :
    ∃ t : F, t ∈ DiamondField ∧ Transcendental ℚ t ∧ Module.finrank ℚ⟮t⟯ F = 5 ∧
      ∀ (n : ℕ) (hn : 0 < n),
        let f := forgetLevel 25 n (by decide) hn
        let z := f.functionFieldMap.hom t
        Module.finrank ℚ⟮z⟯ (curve (25*n) (by omega)).functionField * 60 =
          modularIndex (Gamma1 (25*n)) := by
  obtain ⟨e⟩ := diamond_quotient_rational
  have hg : gonality ℚ DiamondField = 1 := e.gonality_eq.trans gonality_ratFunc
  have hK : IsFunctionField ℚ DiamondField := gonality_pos_iff.mp (by rw [hg]; decide)
  obtain ⟨y,hy,hd⟩ := exists_finrank_adjoin_eq_gonality hK
  let t := algebraMap DiamondField F y
  have ht : Transcendental ℚ t := (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective DiamondField F)).mpr hy
  have hd5 : Module.finrank ℚ⟮t⟯ F = 5 := by
    change Module.finrank ℚ⟮algebraMap DiamondField F y⟯ F = 5
    rw [IntermediateField.finrank_adjoin_simple_algebraMap, hd, hg, diamond_quotient_degree, one_mul]
  refine ⟨t, y.property, ht, hd5, ?_⟩
  intro n hn
  let f := forgetLevel 25 n (by decide) hn
  let : f.IsOver (Spec (.of ℚ)) := ⟨forgetLevel_over (by decide : 4 ≤ 25) hn⟩
  let E := (curve (25*n) (by omega)).functionField
  let φ := f.functionFieldAlgHom ℚ
  let : Algebra F E := φ.toRingHom.toAlgebra
  let : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun q ↦ (φ.commutes q).symm
  have hdeg := Remark35RationalTower.forgetLevel25_degree_mul_index hn
  change Module.finrank φ.fieldRange E * 300 = _ at hdeg
  change Module.finrank ℚ⟮algebraMap F E t⟯ E * 60 = _
  rw [IntermediateField.finrank_adjoin_simple_algebraMap, hd5, ← φ.finrank_fieldRange (fun _ ↦ rfl)]
  calc
    (5 * Module.finrank φ.fieldRange E) * 60 = Module.finrank φ.fieldRange E * 300 := by ring
    _ = _ := hdeg

#print axioms diamond_pencil

#print axioms diamond_quotient_rational
#print axioms diamond_quotient_degree
end
end Remark35
