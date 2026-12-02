import X1191.PrimeFrickeGroup
import X1191.AnalyticFixedField
import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GeneralLinear

/-! The Laurent expansion under Fricke pullback at infinity is the expansion
of the S-translate after the substitution q ↦ qᵖ. -/

open TauCeti RiemannSurface Matrix CongruenceSubgroup MulOpposite
open Subgroup.CompactifiedQuotient _root_.UpperHalfPlane
open scoped MatrixGroups

namespace X1191.PrimeFrickeArithmeticExpansion
open PrimeFrickeGroup
noncomputable section

variable (p : ℕ) [Fact (Nat.Prime p)]

abbrev Field := AnalyticFixedField.FieldOf (Gamma0 p)

def involution : Field p ≃ₐ[ℂ] Field p :=
  Subgroup.compactifiedQuotientConjComap (normalizes p)

theorem involution_square : involution p ^ 2 = 1 := by
  change (Subgroup.compactifiedQuotientConjComap (normalizes p)).trans
    (Subgroup.compactifiedQuotientConjComap (normalizes p)) = _
  rw [← Subgroup.compactifiedQuotientConjComap_trans]
  exact Subgroup.compactifiedQuotientConjComap_of_mem (matrix_square p ▸ (group p).one_mem) _

abbrev posLevel : ℕ+ := ⟨p, (Fact.out : Nat.Prime p).pos⟩

abbrev full := AnalyticFixedField.FieldOf (Gamma p)
abbrev fullMap := Subgroup.compactifiedQuotientComap
  (Subgroup.map_mono (Gamma_le_Gamma0 p) : (Gamma p).map sl2zToPSL2R ≤ group p)

def conjugateAtZero (F : (full p)) := unop (modularFunctionAction p ModularGroup.S) F

theorem expansion (F : (Field p)) :
    laurentQExpansion (cuspDatumInftyGamma p) ((fullMap p) ((involution p) F)) =
      LaurentSeries.expand ℂ (posLevel p) (laurentQExpansion (cuspDatumInftyGamma p)
        ((conjugateAtZero p) ((fullMap p) F))) := by
  let D := cuspDatumInftyGamma p
  let G := (conjugateAtZero p) ((fullMap p) F)
  let f : ℍ → ℂ := fun z ↦ G.finitePart (ofQuotient (Quotient.mk _ z))
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  let c : {r : ℝ // 0 < r} := ⟨p, hp⟩
  have hf : _root_.MeromorphicAt (cuspFunction p f) 0 := by
    simpa [D, f, cuspDatumInftyGamma_scaling, cuspDatumInftyGamma_width] using
      meromorphicAt_cuspFunction_finitePart D G
  have hper : Function.Periodic (f ∘ ofComplex) p := by
    have hh := TauCeti.Subgroup.CuspDatum.periodic_comp_ofComplex_inv_smul D f
      (fun g z ↦ congrArg (fun p ↦ G.finitePart (ofQuotient p))
        (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit z g.val))))
    simpa [D, cuspDatumInftyGamma_scaling, cuspDatumInftyGamma_width] using hh
  have hf' := UpperHalfPlane.meromorphicAt_cuspFunction_pos_real_smul
    hp c hf
  have hp' := UpperHalfPlane.periodic_pos_real_smul_comp_ofComplex hper c
  have hscale := UpperHalfPlane.laurentQExpansion_pos_real_smul
    hp c hf
  have hd := UpperHalfPlane.laurentQExpansion_pnat_mul hp' hf' (posLevel p)
  rw [laurentQExpansion_cuspDatumInftyGamma, laurentQExpansion_cuspDatumInftyGamma]
  have hfun : (fun z : ℍ ↦ ((fullMap p) ((involution p) F)).finitePart (ofQuotient (Quotient.mk _ z))) =
      fun z ↦ f (c • z) := by
    funext z
    simp only [f, G, conjugateAtZero, finitePart_unop_modularFunctionAction, fullMap, involution,
      Subgroup.finitePart_compactifiedQuotientComap, Subgroup.finitePart_compactifiedQuotientConjComap,
      Function.comp_apply, Subgroup.compactifiedQuotientMap_ofQuotient, Subgroup.compactifiedQuotientConj_ofQuotient,
      TauCeti.Setoid.map_of_le_mk]
    change F.finitePart (ofQuotient (Quotient.mk _ ((matrix p) • z))) = _
    have hm : (matrix p) • z = frickeGL ℝ p • z := glPosToPSL2R_smul _ _
    rw [hm, frickeGL_smul_eq_S_smul]
  rw [hfun]
  change UpperHalfPlane.laurentQExpansion p (fun z ↦ f (c • z)) =
    LaurentSeries.expand ℂ (posLevel p) (UpperHalfPlane.laurentQExpansion p f)
  rw [← hscale]
  simpa [c, posLevel] using hd

theorem mem_coeffSubfield (L : Subfield ℂ) (F : (Field p))
    (hF : (conjugateAtZero p) ((fullMap p) F) ∈ coeffSubfield (cuspDatumInftyGamma p) L) :
    (fullMap p) ((involution p) F) ∈ coeffSubfield (cuspDatumInftyGamma p) L := by
  rw [Subgroup.CompactifiedQuotient.mem_coeffSubfield] at hF ⊢
  intro n
  rw [expansion p]
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    change ((LaurentSeries.expand ℂ (posLevel p)) _).coeff (((posLevel p) : ℕ) * (k : ℤ)) ∈ L
    rw [LaurentSeries.coeff_expand_mul (posLevel p) _ k]
    exact hF k
  · rw [LaurentSeries.coeff_expand_of_not_dvd _ _ hn]
    exact L.zero_mem

#print axioms expansion

end
end X1191.PrimeFrickeArithmeticExpansion
