import X1191.PrimeMarkedGenerator
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap

/-! Generation and polynomial relations for the arithmetic modular field, with
the Fricke generator scaled to agree with the integral universal numerator. -/

open Matrix MulOpposite TauCeti TauCeti.RiemannSurface
open Subgroup.CompactifiedQuotient _root_.UpperHalfPlane
open scoped MatrixGroups

namespace X1191.PrimeMarkedPeriodRelations
open PrimeFrickeArithmeticFields
noncomputable section

def periodValues (p : ℕ) [NeZero p] (τ : ℍ) : Fin 2 → ℂ :=
  ![TauCeti.ModularForm.j τ, (12 * (p : ℂ)^2) * frickeFunction (PrimeMarkedGenerator.label p) τ]

variable (p : ℕ) [Fact p.Prime]

private abbrev L := coeffSubfield ModularGroup.cuspDatumInfty ⊥
private def j₁ : L := ⟨ModularGroup.jMeromorphicFunction, ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩
private abbrev level := modularFunctionFieldMapOfLevelOne p

/-- The pullback of the rational level-one modular invariant. -/
def j : XOne p := ⟨level p j₁, by
  rw [PrimeMarkedGenerator.generated]
  exact Subfield.subset_closure (Or.inl ⟨j₁,rfl⟩)⟩

private def f : XOne p := ⟨PrimeMarkedGenerator.fricke p, PrimeMarkedGenerator.fricke_mem p⟩

/-- The generators are j and the Fricke function for the marked point 1/p,
scaled by 12·p² to match the integral Tate expression. -/
def pair : Fin 2 → XOne p := ![j p, (12 * (p : XOne p)^2) * f p]


private theorem levelOne_generated : Subfield.closure ({j₁} : Set L) = ⊤ := by
  apply Subfield.map_injective L.subtype
  rw [RingHom.map_field_closure, Subfield.map_top, Subfield.fieldRange_subtype,
    Set.image_singleton]
  exact ModularGroup.coeffSubfield_cuspDatumInfty_bot.symm

set_option maxHeartbeats 600000 in
/-- These two elements generate the arithmetic function field over ℚ. -/
theorem generated : IntermediateField.adjoin ℚ (Set.range (pair p)) = ⊤ := by
  let E := IntermediateField.adjoin ℚ (Set.range (pair p))
  let B := E.toSubfield.map (XOne p).subtype
  have h₀ : j p ∈ E := IntermediateField.subset_adjoin ℚ (Set.range (pair p)) ⟨0, rfl⟩
  have h₁ : (12 * (p : XOne p)^2) * f p ∈ E := IntermediateField.subset_adjoin ℚ (Set.range (pair p)) ⟨1,rfl⟩
  have hc : (12 * (p : XOne p)^2) ∈ E := by
    rw [← Nat.cast_ofNat (R := XOne p) (n := 12), ← Nat.cast_pow, ← Nat.cast_mul]
    exact E.natCast_mem (12*p^2)
  have hf : f p ∈ E := by
    have h := E.div_mem h₁ hc
    have hp0 : (p : XOne p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
    have hne : (12 * (p : XOne p)^2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hp0)
    rwa [mul_comm, mul_div_cancel_right₀ _ hne] at h
  have hlev : (level p).fieldRange ≤ B := by
    rw [← Subfield.map_top, ← levelOne_generated, RingHom.map_field_closure, Set.image_singleton,
      Subfield.closure_le]
    exact Set.singleton_subset_iff.mpr ⟨j p, h₀, rfl⟩
  have hx : XOne p ≤ B := by
    rw [PrimeMarkedGenerator.generated, Subfield.closure_le]
    exact Set.union_subset hlev (Set.singleton_subset_iff.mpr ⟨f p,hf,rfl⟩)
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y,hy,hyx⟩ := hx x.property
  exact ((XOne p).subtype.injective hyx) ▸ hy

abbrev M := MeromorphicFunction
  ((CongruenceSubgroup.Gamma p).map sl2zToPSL2R).CompactifiedQuotient
abbrev inclusion : XOne p →+* M p := (modularFunctionField p).subtype.comp (XOne p).subtype

private theorem eval_rat (q : ℚ) (τ : ℍ) :
    inclusion p (algebraMap ℚ (XOne p) q) (ofQuotient (Quotient.mk _ τ)) = (↑(q : ℂ) : OnePoint ℂ) := by
  have h : inclusion p (algebraMap ℚ (XOne p) q) = algebraMap ℂ (M p) (q : ℂ) := by simp
  rw [h, MeromorphicFunction.coe_algebraMap]

private theorem eval_pair (i : Fin 2) (τ : ℍ) :
    inclusion p (pair p i) (ofQuotient (Quotient.mk _ τ)) = (periodValues p τ i : OnePoint ℂ) := by
  fin_cases i
  · change (level p j₁ : M p) (ofQuotient (Quotient.mk _ τ)) = _
    rw [coe_modularFunctionFieldMapOfLevelOne_apply, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk]
    simp [j₁, periodValues]
  · have hc : inclusion p (12 * (p : XOne p)^2) = algebraMap ℂ (M p) (12 * (p : ℂ)^2) := by
      simp only [map_mul, map_pow, map_ofNat, map_natCast]
    let x : ((CongruenceSubgroup.Gamma p).map sl2zToPSL2R).CompactifiedQuotient :=
      ofQuotient (Quotient.mk _ τ)
    have hc' : inclusion p (12 * (p : XOne p)^2) x = (((12 * (p : ℂ)^2 : ℂ)) : OnePoint ℂ) := by
      rw [hc, MeromorphicFunction.coe_algebraMap]
    have hf : inclusion p (f p) x = (frickeFunction (PrimeMarkedGenerator.label p) τ : OnePoint ℂ) :=
      frickeMeromorphicFunction_ofQuotient_mk (PrimeMarkedGenerator.label p) τ
    change inclusion p ((12 * (p : XOne p)^2) * f p) x =
      (((12 * (p : ℂ)^2) * frickeFunction (PrimeMarkedGenerator.label p) τ : ℂ) : OnePoint ℂ)
    rw [map_mul]
    exact MeromorphicFunction.mul_apply_of_eq_coe hc' hf

theorem eval_polynomial (P : MvPolynomial (Fin 2) ℚ) (τ : ℍ) :
    inclusion p (MvPolynomial.aeval (pair p) P) (ofQuotient (Quotient.mk _ τ)) =
      (↑(MvPolynomial.aeval (periodValues p τ) P) : OnePoint ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    simp only [MvPolynomial.aeval_C]
    exact eval_rat p q τ
  | add P Q hp hq =>
    simp only [map_add]
    exact MeromorphicFunction.add_apply_of_eq_coe hp hq
  | mul_X P i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact MeromorphicFunction.mul_apply_of_eq_coe hp (eval_pair p i τ)

/-- A rational polynomial vanishes in the arithmetic marked field exactly when
its values vanish at every period on the upper half-plane. -/
theorem relation_iff (P : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.aeval (pair p) P = 0 ↔ ∀ τ : ℍ, MvPolynomial.aeval (periodValues p τ) P = 0 := by
  constructor
  · intro h τ
    have he := eval_polynomial p P τ
    rw [h, map_zero, MeromorphicFunction.coe_zero] at he
    exact OnePoint.coe_injective he.symm
  · intro h
    apply (inclusion p).injective
    rw [map_zero]
    apply Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    intro τ
    rw [eval_polynomial p, h, MeromorphicFunction.coe_zero]

#print axioms generated
#print axioms relation_iff

end
end X1191.PrimeMarkedPeriodRelations
