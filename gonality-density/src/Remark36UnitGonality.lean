import X1191.PrimeRationalProducts
import X1191.PrimeSiegelDegree
import X1191.PrimeUnitIndependence
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.PointSeparation
import TauCeti.FieldTheory.FunctionField.ConstantExtension.LinearDisjoint
import TauCeti.FieldTheory.FunctionField.Gonality.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.LinearDisjoint

/-! A rational gonality upper bound from any nonconstant admissible prime-level Siegel product. -/

open TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open MeromorphicFunction UpperHalfPlane
open scoped IntermediateField MatrixGroups Manifold

namespace Remark36UnitGonality

open X1191 X1191.PrimeArithmeticPeriod X1191.PrimeFrickeArithmeticFields
open X1191.PrimeProduct X1191.PrimeSiegelOrders
noncomputable section

variable {p : ℕ} [Fact p.Prime]

private instance : (PrimeCusps.group p).FiniteIndex := by
  unfold PrimeCusps.group CuspWidths.gammaUpperOne
  infer_instance

private instance : CompactSpace (Surface p) :=
  (PrimeCusps.group p).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

private theorem rat_surjective : Function.Surjective (algebraMap ℚ (⊥ : Subfield ℂ)) := by
  intro c
  obtain ⟨q, hq⟩ := RingHom.mem_fieldRange.mp
    ((bot_le : (⊥ : Subfield ℂ) ≤ (algebraMap ℚ ℂ).fieldRange) c.property)
  exact ⟨q, Subtype.ext hq⟩

private theorem independent_over_prime {V N : Type*} [Field V] [Algebra ℚ V]
    [Field N] [Algebra (⊥ : Subfield ℂ) N] {ι : Type*} {v : ι → V}
    (hv : LinearIndependent ℚ v) (f : V →+* N) :
    LinearIndependent (⊥ : Subfield ℂ) (f ∘ v) :=
  hv.map_of_surjective_injective (algebraMap ℚ (⊥ : Subfield ℂ)) f.toAddMonoidHom rat_surjective
    (fun x hx ↦ f.injective (hx.trans f.map_zero.symm)) (fun q x ↦ by
      change f (q • x) = (algebraMap ℚ (⊥ : Subfield ℂ) q) • f x
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg (fun u : N ↦ u * f x) (RingHom.congr_fun
        (RingHom.ext_rat (f.comp (algebraMap ℚ V)) ((algebraMap (⊥ : Subfield ℂ) N).comp
          (algebraMap ℚ (⊥ : Subfield ℂ)))) q))

section Rational
set_option linter.concreteInstances false
variable [Algebra ℚ (PeriodField p)] [IsScalarTower ℚ ℂ (PeriodField p)]

/-- The arithmetic marked-point field is linearly disjoint from complex constants.
This follows by pulling its rational Laurent expansions back to principal level. -/
private theorem linearDisjoint : (embedding p).fieldRange.LinearDisjoint ℂ := by
  let L := (embedding p).fieldRange
  let b := Module.Basis.ofVectorSpace ℚ L
  let ι : L →+* M p := (upperLevelMap p).toRingHom.comp L.toSubfield.subtype
  apply IntermediateField.LinearDisjoint.of_basis_left b
  apply LinearIndependent.of_comp (upperLevelMap p).toLinearMap
  have hli : LinearIndependent (⊥ : Subfield ℂ) (ι ∘ b) :=
    @independent_over_prime L (M p) _ L.algebra' _ _ _ _ b.linearIndependent ι
  apply linearIndependent_of_mem_coeffSubfield (D := cuspDatumInftyGamma p)
    (K := (⊥ : Subfield ℂ)) _ hli
  intro i
  obtain ⟨x, hx⟩ := (b i).property
  change upperLevelMap p ((b i : L) : PeriodField p) ∈ _
  rw [← hx]
  exact embedding_fourier_rational p x

/-- Extending the constants preserves linear independence over the rational parameter field. -/
private theorem rational_degree_le {F E : Type*} [Field F] [Field E] [Algebra ℚ F]
    [Algebra ℚ E] [Algebra ℂ E] [IsScalarTower ℚ ℂ E] (emb : F →ₐ[ℚ] E)
    (hlin : emb.fieldRange.LinearDisjoint ℂ) (x : F)
    [FiniteDimensional ℚ⟮x⟯ F] [FiniteDimensional ℂ⟮emb x⟯ E] :
    Module.finrank ℚ⟮x⟯ F ≤ Module.finrank ℂ⟮emb x⟯ E := by
  let : Algebra F E := emb.toRingHom.toAlgebra
  let : IsScalarTower ℚ F E := .of_algebraMap_eq fun r ↦ (emb.commutes r).symm
  have h : (IsScalarTower.toAlgHom ℚ F E).fieldRange.LinearDisjoint ℂ := hlin
  let b := Module.finBasis ℚ⟮x⟯ F
  have hb := h.symm'.linearIndependent_adjoin_algebraMap_comp ℚ⟮x⟯ b.linearIndependent
  rw [IntermediateField.range_algebraMap_adjoin_simple, IntermediateField.adjoin_adjoin_right,
    show algebraMap F E x = emb x from rfl] at hb
  simpa only [Fintype.card_fin] using hb.fintype_card_le_finrank

/-- A nonconstant meromorphic representative of an admissible product gives its cusp-degree
bound on rational gonality. -/
theorem gonality_le_of_nonconstant [Fact (4 ≤ p)] (hp : 5 ≤ p)
    (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s) (G : PeriodField p)
    (hG : ∀ τ : ℍ, G (ofQuotient (Quotient.mk _ τ)) = (product p e τ : OnePoint ℂ))
    (hne : ∃ x y, G x ≠ G y) :
    (gonality ℚ (PrimeModuli.K p) : ℝ) ≤ PrimeSiegelDegree.degreeValue p e s := by
  obtain ⟨x, hx⟩ := (PrimeMarkedFourierDescent.mem_range_iff p G).mpr
    (PrimeProductLaurent.rational_coefficients hp e s ha G hG)
  let φ : FiniteHolomorphicMap (Surface p) (OnePoint ℂ) :=
    .ofMDifferentiable G.mdifferentiable hne
  let ι := (comapₐ φ φ.holomorphic φ.nonconstant).comp ratFuncEquiv.toAlgHom
  let : Algebra (RatFunc ℂ) (PeriodField p) := ι.toRingHom.toAlgebra
  let : IsScalarTower ℂ (RatFunc ℂ) (PeriodField p) := isScalarTower_ratFunc φ rfl
  have hX : algebraMap (RatFunc ℂ) (PeriodField p) RatFunc.X = G := by
    change comap φ φ.holomorphic φ.nonconstant (ratFuncEquiv RatFunc.X) = G
    rw [ratFuncEquiv_X]
    exact MeromorphicFunction.ext fun x ↦ by rw [comap_apply, coordinate_apply]; rfl
  have htrans : Transcendental ℂ G :=
    hX ▸ (transcendental_algebraMap_iff
      (FaithfulSMul.algebraMap_injective (RatFunc ℂ) (PeriodField p))).mpr RatFunc.transcendental_X
  have htrans' : Transcendental ℚ x := fun halg ↦
    htrans (hx ▸ (halg.algHom (embedding p)).tower_top ℂ)
  let : FiniteDimensional ℚ⟮x⟯ (XOne p) :=
    (PrimeModuliComparison.function_field p hp).finiteDimensional_adjoin htrans'
  have hdegree : Module.finrank ℂ⟮G⟯ (PeriodField p) = RiemannSurface.degree G := calc
    _ = Module.finrank ℂ⟮algebraMap (RatFunc ℂ) (PeriodField p) RatFunc.X⟯ (PeriodField p) :=
      congrArg (fun z : PeriodField p ↦ Module.finrank ℂ⟮z⟯ (PeriodField p)) hX.symm
    _ = Module.finrank (RatFunc ℂ) (PeriodField p) := finrank_adjoin_algebraMap_X
    _ = RiemannSurface.degree G := finrank_ratFunc_eq_degree φ rfl
  let : FiniteDimensional ℂ⟮G⟯ (PeriodField p) :=
    Module.finite_of_finrank_pos (by rw [hdegree]; exact degree_pos φ)
  let : FiniteDimensional ℂ⟮embedding p x⟯ (PeriodField p) := hx.symm ▸ inferInstance
  have hle := (gonality_le_finrank_adjoin htrans').trans (rational_degree_le (embedding p) linearDisjoint x)
  rw [(PrimeModuliComparison.equiv p hp).gonality_eq, hx, hdegree] at hle
  exact (by exact_mod_cast hle : (gonality ℚ (PrimeModuli.K p) : ℝ) ≤
    RiemannSurface.degree G).trans_eq (PrimeSiegelDegree.map_degree hp e s ha G hG hne)

end Rational

/-- An admissible Siegel product with a nonzero exponent vector bounds rational gonality by
the sum of its positive cusp orders. This applies also to products whose narrow order is zero. -/
theorem gonality_le_degreeValue [Fact (4 ≤ p)] (hp : 5 ≤ p)
    (e : Idx p → ℤ) (s : ℤ) (ha : Admissible p e s) (he : e ≠ 0) :
    (gonality ℚ (PrimeModuli.K p) : ℝ) ≤ PrimeSiegelDegree.degreeValue p e s := by
  let : Algebra ℚ (PeriodField p) :=
    ((algebraMap ℂ (PeriodField p)).comp (algebraMap ℚ ℂ)).toAlgebra
  let : IsScalarTower ℚ ℂ (PeriodField p) := .of_algebraMap_eq' rfl
  obtain ⟨G, hG⟩ := PrimeProduct.exists_meromorphic (by omega : p ≠ 2) e s ha
  apply gonality_le_of_nonconstant hp e s ha G hG
  by_contra! hconst
  apply he
  apply PrimeUnitIndependence.exponents_eq_zero_of_constant hp e
  intro τ
  exact OnePoint.coe_injective ((hG τ).symm.trans <|
    (hconst (ofQuotient (Quotient.mk _ τ))
      (ofQuotient (Quotient.mk _ UpperHalfPlane.I))).trans <| hG UpperHalfPlane.I)

#print axioms gonality_le_of_nonconstant
#print axioms gonality_le_degreeValue

end
end Remark36UnitGonality
