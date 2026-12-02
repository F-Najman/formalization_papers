import Theorem12OpenSpecialization
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.ResidueField
import TauCeti.FieldTheory.IntermediateField.FieldRange

/-! # Specializing a rational coordinate at a valuation -/

open IsLocalRing Polynomial
open scoped IntermediateField

namespace Theorem12.OpenSpecialization

noncomputable section

variable {K F ΓK ΓF : Type*} [Field K] [Field F] [Algebra K F]
  [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓF]
  (vK : Valuation K ΓK) (vF : Valuation F ΓF) [vK.HasExtension vF]

local notation "A" => vK.valuationSubring
local notation "B" => vF.valuationSubring
local notation "k" => ResidueField A
local notation "L" => ResidueField B

private theorem residue_aeval (x : B) (p : A[X]) :
    residue B (aeval x p) = aeval (residue B x) (p.map (residue A)) :=
  map_aeval_eq_aeval_map (by ext a; rfl) p x

private theorem val_aeval (x : B) (p : A[X]) :
    (aeval x p : B).val = aeval (x : F) (p.map (algebraMap A K)) :=
  map_aeval_eq_aeval_map (φ := algebraMap A K) (ψ := algebraMap B F) (by ext a; rfl) p x

private theorem isUnit_aeval (x : B) (hx : Transcendental k (residue B x)) (p : A[X])
    (hp : p.map (residue A) ≠ 0) : IsUnit (aeval x p) := by
  rw [← residue_ne_zero_iff_isUnit, residue_aeval vK vF]
  exact fun h ↦ hp (transcendental_iff.mp hx _ h)

abbrev intermediateValuation (E : IntermediateField K F) : Valuation E ΓF :=
  vF.comap (algebraMap E F)

instance intermediateValuation_extends (E : IntermediateField K F) :
    (intermediateValuation vF E).HasExtension vF := ⟨fun _ _ ↦ Iff.rfl⟩

instance intermediateValuation_extends_base (E : IntermediateField K F) :
    vK.HasExtension (intermediateValuation vF E) where
  val_isEquiv_comap := by
    rw [intermediateValuation, ← Valuation.comap_comp, ← IsScalarTower.algebraMap_eq K E F]
    exact Valuation.HasExtension.val_isEquiv_comap

instance intermediateValuationScalarTower (E : IntermediateField K F) :
    IsScalarTower A (intermediateValuation vF E).valuationSubring B :=
  IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    simp only [Valuation.HasExtension.coe_algebraMap_valuationSubring_eq,
      IsScalarTower.algebraMap_apply K E F]

abbrev intermediateResidueEmbedding (E : IntermediateField K F) :
    ResidueField (intermediateValuation vF E).valuationSubring →ₐ[k] L :=
  IsScalarTower.toAlgHom _ _ _

private theorem coordResidue_range_eq_adjoin (x : B) (hx : Transcendental k (residue B x)) :
    (intermediateResidueEmbedding vK vF K⟮(x : F)⟯).fieldRange = k⟮residue B x⟯ := by
  let w := intermediateValuation vF K⟮(x : F)⟯
  let O := w.valuationSubring
  let f := intermediateResidueEmbedding vK vF K⟮(x : F)⟯
  apply le_antisymm
  · intro l hl
    obtain ⟨t, rfl⟩ := f.mem_fieldRange.mp hl
    obtain ⟨z, rfl⟩ := residue_surjective (R := O) t
    let Z : B := algebraMap O B z
    change residue B Z ∈ k⟮residue B x⟯
    by_cases hz : (Z : F) = 0
    · have hZ : Z = 0 := Subtype.ext hz
      simp [hZ]
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff K (Z : F)).mp
      (show (Z : F) ∈ K⟮(x : F)⟯ from (z : K⟮(x : F)⟯).property)
    obtain ⟨a, P, -, hp, -, hP⟩ := exists_eq_C_mul_map_residue_ne_zero vK p
    obtain ⟨b, Q, -, hq, -, hQ⟩ := exists_eq_C_mul_map_residue_ne_zero vK q
    have hPu := isUnit_aeval vK vF x hx P hP
    have hQu := isUnit_aeval vK vF x hx Q hQ
    let p₀ : B := aeval x P
    let q₀ : B := aeval x Q
    have hp₀ : aeval (x : F) p = algebraMap K F a * (p₀ : F) := by
      rw [hp, map_mul, aeval_C, val_aeval vK vF]
    have hq₀ : aeval (x : F) q = algebraMap K F b * (q₀ : F) := by
      rw [hq, map_mul, aeval_C, val_aeval vK vF]
    rw [hp₀, hq₀] at hpq
    have hb : b ≠ 0 := by
      intro hb
      simp [hb] at hpq
      exact hz (congrArg Subtype.val hpq)
    have hqF : (q₀ : F) ≠ 0 := (hQu.map (algebraMap B F)).ne_zero
    have hrel : (Z : F) * (q₀ : F) = algebraMap K F (a / b) * (p₀ : F) := by
      rw [hpq, map_div₀]
      field_simp
    have hvalP : vF p₀ = 1 := (Valuation.valuationSubring.integers vF).one_of_isUnit hPu
    have hvalQ : vF q₀ = 1 := (Valuation.valuationSubring.integers vF).one_of_isUnit hQu
    have hval : vF Z = vF (algebraMap K F (a / b)) := by
      simpa only [map_mul, hvalP, hvalQ, mul_one] using congrArg vF hrel
    let c : A := ⟨a / b, (Valuation.HasExtension.val_map_le_one_iff vK vF _).mp
      (hval ▸ Z.property)⟩
    have hrel' : Z * q₀ = algebraMap A B c * p₀ := Subtype.ext hrel
    have hqres : residue B q₀ ≠ 0 := (residue_ne_zero_iff_isUnit _).2 hQu
    have hZ : residue B Z = algebraMap k L (residue A c) * residue B p₀ / residue B q₀ := by
      apply (eq_div_iff hqres).2
      simpa only [map_mul, ResidueField.algebraMap_residue] using congrArg (residue B) hrel'
    rw [hZ, show residue B p₀ = _ from residue_aeval vK vF x P,
      show residue B q₀ = _ from residue_aeval vK vF x Q]
    have eval_mem (r : k[X]) : aeval (residue B x) r ∈ k⟮residue B x⟯ := by
      let t := aeval (IntermediateField.AdjoinSimple.gen k (residue B x)) r
      simpa only [t, IntermediateField.AdjoinSimple.coe_aeval_gen_apply] using t.property
    exact div_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (eval_mem _)) (eval_mem _)
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    let t : O := ⟨IntermediateField.AdjoinSimple.gen K (x : F), x.property⟩
    exact f.mem_fieldRange.mpr ⟨residue O t, rfl⟩

/-- An integral rational coordinate with transcendental reduction bounds the gonality of the
residue function field by its generic degree. -/
theorem gonality_residue_le_of_coordinate (x : B) (hx : Transcendental k (residue B x))
    [FiniteDimensional K⟮(x : F)⟯ F] : TauCeti.gonality k L ≤ Module.finrank K⟮(x : F)⟯ F := by
  have hr := residue_finrank_le (intermediateValuation vF K⟮(x : F)⟯) vF
  have heq := (intermediateResidueEmbedding vK vF K⟮(x : F)⟯).finrank_fieldRange (fun _ ↦ rfl)
  rw [coordResidue_range_eq_adjoin vK vF x hx] at heq
  exact (TauCeti.gonality_le_finrank_adjoin hx).trans (heq.trans_le hr)

#print axioms gonality_residue_le_of_coordinate

end

end Theorem12.OpenSpecialization
