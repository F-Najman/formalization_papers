import X1191.AnalyticFixedField
import X1191.PrimeCusps
import X1191.PrimeModuliComparison
import Mathlib.Algebra.Algebra.Hom.Rat

/-! Arithmetic marked functions in both analytic conventions at prime level. -/

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup CongruenceSubgroup MulOpposite TauCeti
open AlgebraicGeometry Filter
open TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open scoped MatrixGroups IntermediateField Topology

namespace X1191.PrimeArithmeticPeriod
open AnalyticFixedField PrimeFrickeArithmeticFields
noncomputable section

variable (p : ℕ) [Fact p.Prime]
private abbrev H := H₁ p
private abbrev A := (H p).map (action p)
abbrev M := FieldOf (Gamma p)
abbrev PeriodField := FieldOf (PrimeCusps.group p)
private abbrev red : SL(2,ℤ) →* SL(2,ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))

theorem principal_le_upper : Gamma p ≤ PrimeCusps.group p := by
  intro g hg
  obtain ⟨ha,hc,hb,hd⟩ := Gamma_mem.mp hg
  exact (CuspWidths.mem_gammaUpperOne _ _).mpr ⟨ha,hd,hc⟩

def toGammaOne : PeriodField p ≃ₐ[ℂ] FieldOf (Gamma1 p) :=
  Subgroup.compactifiedQuotientConjComap PrimeCusps.conjugate

/-- The arithmetic field of marked points inside the full-level complex function field. -/
abbrev intoFull : XOne p →+* M p := PrimeMarkedPeriodRelations.inclusion p

theorem fixed (x : XOne p) (g : G p) (hg : g ∈ H₁ p) :
    action p g x.val = x.val :=
  x.property (⟨_, Subgroup.mem_map_of_mem (action p) hg⟩ : A p)

theorem modular_restriction (γ : SL(2,ℤ)) (x : (FullField p)) :
    unop (modularFunctionAction p γ) (x : (M p)) =
      ((action p ((mapGL (ZMod p) γ)⁻¹) x : (FullField p)) : (M p)) := by
  have hact : action p ((mapGL (ZMod p) γ)⁻¹) =
      unop (modularFunctionFieldGLAction p (mapGL (ZMod p) γ)) := by
    change (unop (modularFunctionFieldGLAction p ((mapGL (ZMod p) γ)⁻¹)))⁻¹ = _
    rw [map_inv, unop_inv, inv_inv]
  rw [hact, ← modularFunctionActionZMod_map]
  change _ = ((unop (modularFunctionFieldGLAction p (red p γ : SL(2,ZMod p)).toGL) x : (FullField p)) : (M p))
  rw [modularFunctionFieldGLAction_toGL, coe_unop_modularFunctionFieldActionZMod_apply]

private theorem arithmetic_fixed (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma1 p) (x : (XOne p)) :
    unop (modularFunctionAction p γ) ((intoFull p) x) = (intoFull p) x := by
  change unop (modularFunctionAction p γ) ((x.val : (FullField p)) : (M p)) = _
  rw [modular_restriction p]
  have hg : mapGL (ZMod p) γ ∈ H p := by
    change γ ∈ (H p).comap (mapGL (ZMod p))
    rwa [comap_mapGL_GL2Mirabolic]
  exact congrArg (fun t : FullField p ↦ (t : (M p))) (fixed p x _ ((H p).inv_mem hg))

/-- Pullback on meromorphic functions from Γ₁(p) to the full-level curve. -/
abbrev levelMap := Subgroup.compactifiedQuotientComap
  (Subgroup.map_mono (Gamma_le_Gamma1 p) : (Gamma p).map sl2zToPSL2R ≤ (Gamma1 p).map sl2zToPSL2R)

abbrev changeBasis : G p := mapGL (ZMod p) ModularGroup.S

private theorem swap_diagonal (d : (ZMod p)ˣ) :
    changeBasis p * diagGL ![1, d] = diagGL ![d, 1] * changeBasis p := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [changeBasis, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S, diagGL]

/-- A full-level arithmetic function invariant under the row stabilizer of (0,1)
has rational Laurent coefficients at infinity after conjugation to the Γ¹ convention. -/
theorem coeff_rational (F : modularFunctionField p)
    (hF : ∀ g ∈ GL2Mirabolic (ZMod p), unop (modularFunctionFieldGLAction p g) F = F) :
    (unop (modularFunctionFieldGLAction p (changeBasis p)) F).val ∈
      coeffSubfield (cuspDatumInftyGamma p) ⊥ := by
  apply forall_modularFunctionFieldDiagAction_apply_eq_iff.mp
  intro d
  have hm : diagGL ![d, 1] ∈ GL2Mirabolic (ZMod p) := by
    simp [GL2Mirabolic.mem_iff, diagGL]
  rw [← unop_modularFunctionFieldGLAction_diagGL]
  have h := congrArg (fun g : G p ↦ unop (modularFunctionFieldGLAction p g) F) (swap_diagonal p d)
  simpa only [map_mul, unop_mul, RingAut.mul_apply, hF _ hm] using h

private def toRange : XOne p →+* (levelMap p).fieldRange :=
  (intoFull p).codRestrict (levelMap p).fieldRange.toSubfield fun x ↦ by
    exact (range_iff (Gamma_le_Gamma1 p) _).mpr fun γ hγ ↦ arithmetic_fixed p γ hγ x

private def onGammaOne : XOne p →+* FieldOf (Gamma1 p) :=
  (levelMap p).equivFieldRange.symm.toRingHom.comp (toRange p)

private theorem onGammaOne_spec (x : (XOne p)) : levelMap p ((onGammaOne p) x) = (intoFull p) x := by
  exact congrArg Subtype.val ((levelMap p).equivFieldRange.apply_symm_apply ((toRange p) x))

set_option linter.concreteInstances false
variable [Algebra ℚ (PeriodField p)]

/-- The canonical arithmetic embedding into the compact Γ¹(p) function field, using
S-conjugation to transport the marked-point convention. -/
def embedding : XOne p →ₐ[ℚ] PeriodField p :=
  ((toGammaOne p).symm.toRingHom.comp (onGammaOne p)).toRatAlgHom

/-- Pulling back the marked-point meromorphic function in the Γ₁ convention
recovers the original arithmetic function at full level. -/
theorem embedding_spec (x : (XOne p)) : levelMap p (toGammaOne p ((embedding p) x)) = (intoFull p) x := by
  change levelMap p (toGammaOne p ((toGammaOne p).symm ((onGammaOne p) x))) = _
  rw [AlgEquiv.apply_symm_apply, onGammaOne_spec]

/-- Pull the paper's Γ¹-convention function to the principal level. -/
abbrev upperLevelMap := Subgroup.compactifiedQuotientComap
  (Subgroup.map_mono (principal_le_upper p) : (Gamma p).map sl2zToPSL2R ≤ (PrimeCusps.group p).map sl2zToPSL2R)

theorem embedding_at_infty (x : (XOne p)) : upperLevelMap p ((embedding p) x) =
    unop (modularFunctionAction p ModularGroup.S) ((intoFull p) x) := by
  apply meromorphicFunction_ext
  intro τ
  rw [modularFunctionAction_apply_ofQuotient]
  have h := congrArg (fun F : M p ↦ F (ofQuotient (Quotient.mk _ (ModularGroup.S • τ))))
    ((embedding_spec p) x)
  simp only [upperLevelMap, levelMap, toGammaOne, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk,
    Subgroup.compactifiedQuotientConjComap_apply, Subgroup.compactifiedQuotientConj_ofQuotient,
    Subgroup.quotientConjHomeomorph_mk, UpperHalfPlane.sl2zToPSL2R_smul,
    ← mul_smul, ModularGroup.S_mul_S_eq, ModularGroup.SL_neg_smul, one_smul] at h ⊢
  exact h

/-- Functions in the arithmetic marked-point field have rational Laurent coefficients
at infinity for the marking τ/p; coefficients are read at width p. -/
theorem embedding_fourier_rational (x : (XOne p)) :
    upperLevelMap p ((embedding p) x) ∈ coeffSubfield (cuspDatumInftyGamma p) ⊥ := by
  rw [embedding_at_infty p]
  have hc := (coeff_rational p) x.val (fun g hg ↦ by
    have ht := x.property (⟨_, Subgroup.mem_map_of_mem (action p) ((H p).inv_mem hg)⟩ : (A p))
    change (unop (modularFunctionFieldGLAction p g⁻¹))⁻¹ x.val = x.val at ht
    simpa only [map_inv, unop_inv, inv_inv] using ht)
  change unop (modularFunctionAction p ModularGroup.S) (x.val : (M p)) ∈ _
  rw [modular_restriction p]
  change ((unop (modularFunctionFieldGLAction p (changeBasis p)⁻¹))⁻¹ x.val : (M p)) ∈ _
  simpa only [map_inv, unop_inv, inv_inv] using hc


open _root_.UpperHalfPlane

private abbrev Poly := MvPolynomial (Fin 2) ℚ
private abbrev pair := PrimeMarkedPeriodRelations.pair p

variable [Fact (4 ≤ p)] (hp : 5 ≤ p)

/-- The full-level meromorphic function representing a regular rational section in the
Γ₁ convention of the marked point 1/p. -/
def meromorphic (s : Γ(PrimeModuli.Y p, ⊤)) : M p :=
  (intoFull p) ((PrimeModuliComparison.equiv p hp).symm ((PrimeModuli.Y p).germToFunctionField ⊤ s))

private theorem as_fraction (x : XOne p) :
    ∃ P q : Poly, MvPolynomial.aeval (pair p) q ≠ 0 ∧
      x = MvPolynomial.aeval (pair p) P / MvPolynomial.aeval (pair p) q := by
  by_cases hx : x = 0
  · exact ⟨0, 1, by simp, by simp [hx]⟩
  have hm : x ∈ IntermediateField.adjoin ℚ (Set.range (pair p)) := by
    rw [PrimeMarkedPeriodRelations.generated p]
    trivial
  obtain ⟨p,q,h⟩ := (IntermediateField.mem_adjoin_range_iff ℚ (pair p) x).mp hm
  refine ⟨p, q, ?_, h⟩
  intro hq
  exact hx (by simpa [hq] using h)

private theorem equiv_polynomial (P : Poly) :
    (PrimeModuliComparison.equiv p hp) (MvPolynomial.aeval (pair p) P) = MvPolynomial.aeval (PrimeModuliTate.pair p) P := by
  change (PrimeModuliComparison.equiv p hp).toAlgHom (MvPolynomial.aeval (pair p) P) = _
  rw [MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f : Fin 2 → PrimeModuli.K p ↦ MvPolynomial.aeval f P) (funext (PrimeModuliComparison.equiv_pair p hp))

private theorem dense_nonzero {q : Poly} (hq : MvPolynomial.aeval (pair p) q ≠ 0) :
    Dense {τ : ℍ | MvPolynomial.aeval (PrimeMarkedPeriodRelations.periodValues p τ) q ≠ 0} := by
  let F := (intoFull p) (MvPolynomial.aeval (pair p) q)
  have hF : F ≠ 0 := (map_ne_zero_iff _ (intoFull p).injective).mpr hq
  have hd : Dense {x | F.finitePart x ≠ 0} := by
    intro x
    have := (chartAt ℂ x).nhdsNE_neBot (mem_chart_source ℂ x)
    exact ((MeromorphicFunction.eventually_finitePart_ne_zero hF x).frequently.filter_mono
      nhdsWithin_le_nhds).mem_closure
  have hm := hd.preimage (isOpenMap_ofQuotient.comp isOpenMap_quotient_mk'_mul)
  apply hm.mono
  intro τ hτ
  change F.finitePart (ofQuotient (Quotient.mk _ τ)) ≠ 0 at hτ
  change MvPolynomial.aeval _ _ ≠ 0
  rwa [← MeromorphicFunction.finitePart_of_eq_coe (PrimeMarkedPeriodRelations.eval_polynomial p q τ)]

/-- The values of every regular section and of its meromorphic representative agree on a
dense subset of the upper half-plane. -/
theorem dense_agreement (s : Γ(PrimeModuli.Y p, ⊤)) :
    Dense {τ : ℍ | meromorphic p hp s (ofQuotient (Quotient.mk _ τ)) =
      (↑(PrimeModuliTate.evaluate p s τ) : OnePoint ℂ)} := by
  let x := (PrimeModuliComparison.equiv p hp).symm ((PrimeModuli.Y p).germToFunctionField ⊤ s)
  obtain ⟨P,q,hq,hx⟩ := as_fraction p x
  have hs : s * PrimeModuliTate.sectionPolynomial p q = PrimeModuliTate.sectionPolynomial p P := by
    apply (PrimeModuli.Y p).germToFunctionField_injective ⊤
    have h := congrArg (PrimeModuliComparison.equiv p hp) ((eq_div_iff hq).mp hx)
    simpa only [map_mul, equiv_polynomial p hp, x, AlgEquiv.apply_symm_apply,
      PrimeModuliTate.germ_polynomial] using h
  apply (dense_nonzero p hq).mono
  intro τ hτ
  have he := congrFun (congrArg (PrimeModuliTate.evaluate p) hs) τ
  simp only [map_mul, Pi.mul_apply, PrimeModuliTate.eval_polynomial, PrimeModuliTate.period_values p hp] at he
  change (intoFull p) x _ = _
  rw [hx, div_eq_mul_inv, map_mul, map_inv₀]
  rw [MeromorphicFunction.mul_apply_of_eq_coe (PrimeMarkedPeriodRelations.eval_polynomial p P τ)
    (MeromorphicFunction.inv_apply_of_eq_coe (PrimeMarkedPeriodRelations.eval_polynomial p q τ) hτ)]
  exact congrArg (fun a : ℂ ↦ (a : OnePoint ℂ)) (by simpa [div_eq_mul_inv] using ((eq_div_iff hτ).mpr he).symm)

/-- A continuous expression for the period values of a section agrees everywhere with
the associated meromorphic function, including periods where a chosen denominator vanishes. -/
theorem everywhere_of_continuous (s : Γ(PrimeModuli.Y p, ⊤)) (h : ℍ → OnePoint ℂ) (hh : Continuous h)
    (he : ∀ τ, (↑(PrimeModuliTate.evaluate p s τ) : OnePoint ℂ) = h τ) (τ : ℍ) :
    meromorphic p hp s (ofQuotient (Quotient.mk _ τ)) = h τ := by
  have hc : Continuous (fun z : ℍ ↦ meromorphic p hp s (ofQuotient (Quotient.mk _ z))) :=
    (meromorphic p hp s).mdifferentiable.continuous.comp
      (continuous_ofQuotient.comp continuous_quotient_mk')
  apply closure_minimal _ (isClosed_eq hc hh) (dense_agreement p hp s τ)
  intro z hz
  exact hz.trans (he z)

/-- The compact analytic function corresponding to a regular section over ℚ. -/
def analyticSection (s : Γ(PrimeModuli.Y p, ⊤)) : PeriodField p :=
  embedding p ((PrimeModuliComparison.equiv p hp).symm ((PrimeModuli.Y p).germToFunctionField ⊤ s))

/-- Pullback of a rational algebraic modular unit to the compact complex period curve. -/
abbrev analyticUnit (u : Γ(PrimeModuli.Y p, ⊤)ˣ) : PeriodField p := analyticSection p hp u.val

theorem regular_value (s : Γ(PrimeModuli.Y p, ⊤)) (τ : ℍ) :
    analyticSection p hp s (ofQuotient (Quotient.mk _ τ)) =
      (↑(PrimeModuliTate.evaluate p s (ModularGroup.S • τ)) : OnePoint ℂ) := by
  have hh := everywhere_of_continuous p hp s _ (OnePoint.continuous_coe.comp (PrimeModuli.continuous_section p s))
    (fun _ ↦ rfl) (ModularGroup.S • τ)
  have hz := congrArg (fun F : M p ↦ F (ofQuotient (Quotient.mk _ τ)))
    (embedding_at_infty p ((PrimeModuliComparison.equiv p hp).symm ((PrimeModuli.Y p).germToFunctionField ⊤ s)))
  simp only [upperLevelMap, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk,
    modularFunctionAction_apply_ofQuotient] at hz
  exact hz.trans hh

theorem unit_order_open (u : Γ(PrimeModuli.Y p, ⊤)ˣ) (τ : ℍ) :
    MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ)) (analyticUnit p hp u) = 0 := by
  rw [MeromorphicFunction.order_eq_zero_iff, regular_value]
  have hn := (Units.map ((Pi.evalRingHom (fun _ : ℍ ↦ ℂ) (ModularGroup.S • τ)).comp
    (PrimeModuliTate.evaluate p)).toMonoidHom u).ne_zero
  exact ⟨fun h ↦ hn (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩

#print axioms embedding_fourier_rational
#print axioms unit_order_open

end
end X1191.PrimeArithmeticPeriod
