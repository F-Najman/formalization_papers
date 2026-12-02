import X1191.PrimeArithmeticPeriod

/-! A meromorphic function on the paper's Γ¹(p) quotient descends to the
arithmetic marked-point field exactly when its Fourier expansion is rational. -/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup MulOpposite TauCeti
open Subgroup.CompactifiedQuotient
open scoped MatrixGroups

namespace X1191.PrimeMarkedFourierDescent
open PrimeFrickeArithmeticFields PrimeArithmeticPeriod
noncomputable section

variable (p : ℕ) [Fact p.Prime]

private abbrev H := H₁ p
private abbrev R (g : G p) := unop (modularFunctionFieldGLAction p g)
private abbrev D := cuspDatumInftyGamma p

private theorem Rmul (a b : (G p)) (x : (FullField p)) : (R p) (a*b) x = (R p) b ((R p) a x) := by
  rw [R, map_mul, unop_mul, RingAut.mul_apply]

private theorem slR (g : SL(2,ℤ)) (x : (FullField p)) :
    ((R p) (mapGL (ZMod p) g) x : (M p)) = unop (modularFunctionAction p g) (x : (M p)) := by
  rw [← modularFunctionActionZMod_map]
  change (unop (modularFunctionFieldGLAction p
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).toGL)) x : (M p)) = _
  rw [modularFunctionFieldGLAction_toGL, coe_unop_modularFunctionFieldActionZMod_apply]

private theorem diagonal_mem (d : (ZMod p)ˣ) : diagGL ![d, 1] ∈ H p := by
  simp [GL2Mirabolic.mem_iff, diagGL]

private theorem decomposes (g : (G p)) (hg : g ∈ (H p)) :
    ∃ γ ∈ Gamma1 p, mapGL (ZMod p) γ * diagGL ![g.det, 1] = g := by
  let m := diagGL ![g.det, 1]
  let t := g * m⁻¹
  have ht : t ∈ H p := (H p).mul_mem hg ((H p).inv_mem (diagonal_mem p _))
  have hdet : t.det = 1 := by simp [t, m, det_diagGL, Fin.prod_univ_two]
  have hgl := Matrix.GeneralLinearGroup.toGL_slFactor_of_det_eq_one hdet
  obtain ⟨γ, hγ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := p) t.slFactor
  have he : mapGL (ZMod p) γ = t := (congrArg (fun v : SL(2,ZMod p) ↦ v.toGL) hγ).trans hgl
  refine ⟨γ, ?_, ?_⟩
  · rw [← comap_mapGL_GL2Mirabolic]
    change mapGL (ZMod p) γ ∈ (H p)
    rw [he]
    exact ht
  · rw [he]
    exact inv_mul_cancel_right g m

private theorem swap (d : (ZMod p)ˣ) :
    (changeBasis p) * diagGL ![d,1] =
      diagGL ![1,d] * (changeBasis p) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [changeBasis, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S, diagGL]

private theorem toGammaOne_at_full (f : PeriodField p) :
    (levelMap p) ((PrimeArithmeticPeriod.toGammaOne p) f) = unop (modularFunctionAction p ModularGroup.S) ((upperLevelMap p) f) := by
  apply meromorphicFunction_ext
  intro τ
  rw [modularFunctionAction_apply_ofQuotient]
  simp only [levelMap, upperLevelMap, PrimeArithmeticPeriod.toGammaOne, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk,
    Subgroup.compactifiedQuotientConjComap_apply, Subgroup.compactifiedQuotientConj_ofQuotient,
    Subgroup.quotientConjHomeomorph_mk, UpperHalfPlane.sl2zToPSL2R_smul]

set_option linter.concreteInstances false
variable [Algebra ℚ (PeriodField p)]

/-- The image of the arithmetic marked-point field on Γ¹ is exactly the
subfield whose Laurent coefficients at infinity are rational, read at width p. -/
theorem mem_range_iff (f : PeriodField p) : f ∈ Set.range (embedding p) ↔
    (upperLevelMap p) f ∈ coeffSubfield (cuspDatumInftyGamma p) ⊥ := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (embedding_fourier_rational p) x
  · intro hf
    let y : FullField p := ⟨(upperLevelMap p) f, coeffSubfield_mono (D p) bot_le hf⟩
    let x := (R p) (changeBasis p) y
    have hx : (x : (M p)) = (levelMap p) ((PrimeArithmeticPeriod.toGammaOne p) f) := (slR p ModularGroup.S y).trans (toGammaOne_at_full p f).symm
    have hsl (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma1 p) : (R p) (mapGL (ZMod p) γ) x = x := by
      apply Subtype.ext
      rw [slR p, hx]
      apply (AnalyticFixedField.range_iff (Gamma_le_Gamma1 p) _).mp
        (show (levelMap p) ((PrimeArithmeticPeriod.toGammaOne p) f) ∈ (levelMap p).fieldRange from ⟨_, rfl⟩) γ hγ
    have hdiag (d : (ZMod p)ˣ) : (R p) (diagGL ![d,1]) x = x := by
      change (R p) _ ((R p) (changeBasis p) y) = _
      rw [← Rmul p, swap p, Rmul p]
      have hd := (forall_modularFunctionFieldDiagAction_apply_eq_iff (F := y)).mpr hf d
      rw [← unop_modularFunctionFieldGLAction_diagGL] at hd
      rw [show (R p) (diagGL ![1,d]) y = y from hd]
    have hfixed (g : (G p)) (hg : g ∈ (H p)) : (R p) g x = x := by
      obtain ⟨γ, hγ, he⟩ := decomposes p g hg
      rw [← he, Rmul p, hsl γ hγ, hdiag]
    have hin : x ∈ XOne p := by
      rintro ⟨_, g, hg, rfl⟩
      change (unop (modularFunctionFieldGLAction p g))⁻¹ x = x
      simpa only [R, map_inv, unop_inv] using hfixed _ ((H p).inv_mem hg)
    refine ⟨⟨x, hin⟩, (PrimeArithmeticPeriod.toGammaOne p).injective ((levelMap p).injective ?_)⟩
    exact ((embedding_spec p) _).trans hx

#print axioms mem_range_iff

end
end X1191.PrimeMarkedFourierDescent
