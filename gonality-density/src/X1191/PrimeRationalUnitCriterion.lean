import X1191.PrimeArithmeticPeriod
import X1191.PrimeSiegelOrders
import TauCeti.AlgebraicGeometry.Scheme.Regular
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus

/-! Regularity of an arithmetic function detected on the complex period plane. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open RiemannSurface Subgroup.CompactifiedQuotient
open _root_.UpperHalfPlane
open scoped MatrixGroups

namespace X1191.PrimeRationalUnitCriterion
open PrimeArithmeticPeriod PrimeFrickeArithmeticFields
noncomputable section

variable (p : ℕ) [Fact p.Prime] [Fact (4 ≤ p)]

private abbrev S := Spec (.of ℚ)

local instance : SmoothOfRelativeDimension 1 ((PrimeModuli.Y p) ↘ S) := PrimeModuli.smooth_curve p
local instance : Smooth ((PrimeModuli.Y p) ↘ S) := SmoothOfRelativeDimension.smooth 1 ((PrimeModuli.Y p) ↘ S)
local instance : IsLocallyNoetherian (PrimeModuli.Y p) := LocallyOfFiniteType.isLocallyNoetherian ((PrimeModuli.Y p) ↘ S)
local instance : IsAffine (PrimeModuli.Y p) := PrimeModuli.affine p

private theorem exists_uniformizedPoint_of_closed (x : (PrimeModuli.Y p)) (hx : IsClosed ({x} : Set (PrimeModuli.Y p))) :
    ∃ τ : ℍ, (PrimeModuli.uniformizedPoint p) τ = x := by
  obtain ⟨f, hf, hfx⟩ :=
    ComplexPointDensity.exists_point_over_closed (C := ℂ) ((PrimeModuli.Y p) ↘ S) x hx
  obtain ⟨z, hz⟩ := (gamma1QuotientEquivYOnePoints p Fact.out).surjective (f ≫ prod.snd)
  obtain ⟨τ, rfl⟩ := Quotient.exists_rep z
  refine ⟨τ, ?_⟩
  rw [← hfx]
  unfold PrimeModuli.uniformizedPoint PrimeModuli.complexPoint
  rw [hz, ← hf]
  apply congrArg (fun g : Spec (.of ℂ) ⟶ (PrimeModuli.Y p) ↦ g (IsLocalRing.closedPoint ℂ))
  change prod.lift (f ≫ prod.fst) (f ≫ prod.snd) = f
  rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]

private theorem mem_basicOpen_iff (a : Γ(PrimeModuli.Y p, ⊤)) (τ : ℍ) :
    (PrimeModuli.uniformizedPoint p) τ ∈ (PrimeModuli.Y p).basicOpen a ↔
      (PrimeModuliTate.evaluate p) a τ ≠ 0 := by
  change IsLocalRing.closedPoint ℂ ∈ ((PrimeModuli.complexPoint p) τ) ⁻¹ᵁ (PrimeModuli.Y p).basicOpen a ↔ _
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
  change (IsLocalRing.closedPoint ℂ : PrimeSpectrum ℂ) ∈
      PrimeSpectrum.basicOpen ((PrimeModuliTate.evaluate p) a τ) ↔ _
  rw [PrimeSpectrum.mem_basicOpen]
  change (PrimeModuliTate.evaluate p) a τ ∉ IsLocalRing.maximalIdeal ℂ ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

private theorem section_fraction (x : (PrimeModuli.Y p)) (g : (PrimeModuli.Y p).presheaf.stalk x) :
    ∃ a b : Γ(PrimeModuli.Y p, ⊤), x ∈ (PrimeModuli.Y p).basicOpen b ∧
      algebraMap ((PrimeModuli.Y p).presheaf.stalk x) (PrimeModuli.Y p).functionField g * (PrimeModuli.Y p).germToFunctionField ⊤ b =
        (PrimeModuli.Y p).germToFunctionField ⊤ a := by
  have hx : x ∈ (⊤ : (PrimeModuli.Y p).Opens) := trivial
  let y : (⊤ : (PrimeModuli.Y p).Opens) := ⟨x, hx⟩
  let := TopCat.Presheaf.algebra_section_stalk (PrimeModuli.Y p).presheaf y
  let P := (isAffineOpen_top (PrimeModuli.Y p)).primeIdealOf y
  have : IsLocalization.AtPrime ((PrimeModuli.Y p).presheaf.stalk x) P.asIdeal :=
    (isAffineOpen_top (PrimeModuli.Y p)).isLocalization_stalk y
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj P.asIdeal.primeCompl g
  have hb : x ∈ (PrimeModuli.Y p).basicOpen b.val :=
    ((isAffineOpen_top (PrimeModuli.Y p)).mem_basicOpen_iff_notMem_primeIdealOf ⟨x,trivial⟩ b.val).mpr b.property
  refine ⟨a, b.val, hb, ?_⟩
  have h := congrArg (algebraMap ((PrimeModuli.Y p).presheaf.stalk x) (PrimeModuli.Y p).functionField) hab
  rw [map_mul] at h
  change algebraMap ((PrimeModuli.Y p).presheaf.stalk x) (PrimeModuli.Y p).functionField g *
      algebraMap ((PrimeModuli.Y p).presheaf.stalk x) (PrimeModuli.Y p).functionField ((PrimeModuli.Y p).presheaf.germ ⊤ x hx b.val) =
      algebraMap ((PrimeModuli.Y p).presheaf.stalk x) (PrimeModuli.Y p).functionField ((PrimeModuli.Y p).presheaf.germ ⊤ x hx a) at h
  rwa [(PrimeModuli.Y p).algebraMap_germ_eq_germToFunctionField hx b.val,
    (PrimeModuli.Y p).algebraMap_germ_eq_germToFunctionField hx a] at h

set_option linter.concreteInstances false
variable [Algebra ℚ (PeriodField p)]

variable (hp : 5 ≤ p)
private abbrev asMeromorphic (f : PrimeModuli.K p) := embedding p ((PrimeModuliComparison.equiv p hp).symm f)

private theorem no_positive_order {f : (PrimeModuli.K p)} {x : (PrimeModuli.Y p)} (hx : Order.coheight x = 1)
    (hval : ∀ τ : ℍ, ∃ z : ℂ, z ≠ 0 ∧
      asMeromorphic p hp f (ofQuotient (Quotient.mk _ τ)) = (z : OnePoint ℂ)) :
    ¬ 0 < (PrimeModuli.Y p).ord f x := by
  intro hpos
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hpos
  have hreg := isRegularLocalRing_stalk_of_smooth ((PrimeModuli.Y p) ↘ S) x
  have : IsDiscreteValuationRing ((PrimeModuli.Y p).presheaf.stalk x) :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr (by
      rw [ringKrullDim_stalk_eq_coheight, hx]
      rfl)
  obtain ⟨g, hg⟩ := TauCeti.AlgebraicGeometry.Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg hpos.le
  obtain ⟨a, b, hb, he⟩ := section_fraction p x g
  rw [hg] at he
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  have hb' : (PrimeModuli.Y p).germToFunctionField ⊤ b ≠ 0 :=
    (map_ne_zero_iff _ ((PrimeModuli.Y p).germToFunctionField_injective ⊤)).mpr hb0
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at he
    exact (mul_ne_zero hf hb') he
  have hb_ord := (TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_eq_zero_iff hb0 trivial hx).mpr hb
  have ha_ord : 0 < (PrimeModuli.Y p).ord ((PrimeModuli.Y p).germToFunctionField ⊤ a) x := by
    rw [← he, Scheme.ord_mul hf hb', hb_ord, add_zero]
    exact hpos
  have ha : x ∉ (PrimeModuli.Y p).basicOpen a := by
    intro ha
    exact ha_ord.ne' ((TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_eq_zero_iff
      ha0 trivial hx).mpr ha)
  have hdim (y : (PrimeModuli.Y p)) : Order.coheight y ≤ 1 := by
    have hdim : topologicalKrullDim (PrimeModuli.Y p) = 1 :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension ((PrimeModuli.Y p) ↘ S)
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans hdim.le
  have hclosed : IsClosed ({x} : Set (PrimeModuli.Y p)) :=
    TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hdim hx
  obtain ⟨τ, hτ⟩ := exists_uniformizedPoint_of_closed p x hclosed
  have hτb : (PrimeModuliTate.evaluate p) b τ ≠ 0 :=
    (mem_basicOpen_iff p b τ).mp (hτ.symm ▸ hb)
  have hτa : (PrimeModuliTate.evaluate p) a τ = 0 := by
    by_contra hne
    exact ha (hτ ▸ (mem_basicOpen_iff p a τ).mpr hne)
  let σ := ModularGroup.S • τ
  have hσ : ModularGroup.S • σ = τ := by
    change ModularGroup.S • (ModularGroup.S • τ) = τ
    rw [← mul_smul, ModularGroup.S_mul_S_eq, ModularGroup.SL_neg_smul, one_smul]
  obtain ⟨z, hz, hzf⟩ := hval σ
  let point : ((PrimeCusps.group p).map sl2zToPSL2R).CompactifiedQuotient := ofQuotient (Quotient.mk _ σ)
  have hbval := PrimeArithmeticPeriod.regular_value p hp b σ
  have haval := PrimeArithmeticPeriod.regular_value p hp a σ
  rw [hσ] at hbval haval
  have he' := congrArg (fun u : (PrimeModuli.K p) ↦ asMeromorphic p hp u point) he
  change asMeromorphic p hp (f * (PrimeModuli.Y p).germToFunctionField ⊤ b) point =
    asMeromorphic p hp ((PrimeModuli.Y p).germToFunctionField ⊤ a) point at he'
  simp only [asMeromorphic, map_mul] at he'
  change (asMeromorphic p hp f * analyticSection p hp b)
    (ofQuotient (Quotient.mk _ σ)) = analyticSection p hp a
      (ofQuotient (Quotient.mk _ σ)) at he'
  rw [MeromorphicFunction.mul_apply_of_eq_coe hzf hbval, haval, hτa] at he'
  exact mul_ne_zero hz hτb (OnePoint.coe_injective he')

/-- A marked arithmetic modular function which is finite and nonzero at every interior
complex period comes from a global regular unit on the rational modular open. -/
theorem exists_unit (f : XOne p)
    (hval : ∀ τ : ℍ, ∃ z : ℂ, z ≠ 0 ∧
      embedding p f (ofQuotient (Quotient.mk _ τ)) = (z : OnePoint ℂ)) :
    ∃ u : Γ(PrimeModuli.Y p, ⊤)ˣ, (PrimeModuli.Y p).germToFunctionField ⊤ u.val = PrimeModuliComparison.equiv p hp f := by
  let g := PrimeModuliComparison.equiv p hp f
  have hf : f ≠ 0 := by
    intro hf
    obtain ⟨z, hz, he⟩ := hval I
    rw [hf, map_zero, MeromorphicFunction.coe_zero] at he
    exact hz (OnePoint.coe_injective he.symm)
  have hg : g ≠ 0 := (map_ne_zero (PrimeModuliComparison.equiv p hp)).mpr hf
  have hval' : ∀ τ : ℍ, ∃ z : ℂ, z ≠ 0 ∧
      asMeromorphic p hp g (ofQuotient (Quotient.mk _ τ)) = (z : OnePoint ℂ) := by
    simpa [asMeromorphic, g] using hval
  have hinv : ∀ τ : ℍ, ∃ z : ℂ, z ≠ 0 ∧
      asMeromorphic p hp g⁻¹ (ofQuotient (Quotient.mk _ τ)) = (z : OnePoint ℂ) := by
    intro τ
    obtain ⟨z, hz, he⟩ := hval' τ
    refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
    simp only [asMeromorphic, map_inv₀]
    exact MeromorphicFunction.inv_apply_of_eq_coe he hz
  have : IsRegular (PrimeModuli.Y p) := ⟨isRegularLocalRing_stalk_of_smooth ((PrimeModuli.Y p) ↘ S)⟩
  let gUnit : (PrimeModuli.Y p).functionFieldˣ := Units.mk0 g hg
  exact TauCeti.AlgebraicGeometry.Scheme.exists_unit_germToFunctionField_eq_of_ord_eq_zero_of_isIntegrallyClosed
    (X := (PrimeModuli.Y p)) (U := ⊤) (fun _ _ ↦ inferInstance) (f := gUnit) (by
      intro x _
      have h₁ := no_positive_order p hp x.property hval'
      have h₂ := no_positive_order p hp x.property hinv
      rw [Scheme.ord_inv] at h₂
      change (PrimeModuli.Y p).ord g x = 0
      omega)

#print axioms exists_unit

end
end X1191.PrimeRationalUnitCriterion
