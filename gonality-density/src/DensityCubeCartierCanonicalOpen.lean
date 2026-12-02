import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.CanonicalSection
import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf

/-! # The canonical line-bundle section cuts out a Cartier boundary -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme CartierDivisor
open AlgebraicGeometry.Scheme.IdealSheafData

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {X : Scheme.{u}} [IsIntegral X]

private theorem rationalFunctionsEquiv_section_smul {D : CartierDivisor X}
    {V : X.Opens} [Nonempty V] (s : Γ(D.sheaf, V)) (a : Γ(X, V)) :
    rationalFunctionsEquiv V (AlgebraicGeometry.Scheme.Modules.Hom.app D.sheafι V (a • s)) =
      X.germToFunctionField V a *
        rationalFunctionsEquiv V (AlgebraicGeometry.Scheme.Modules.Hom.app D.sheafι V s) := by
  rw [AlgebraicGeometry.Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra]

private theorem exists_cartierEquation_generator {D : CartierDivisor X}
    {V : X.Opens} [Nonempty V] (f : X.functionFieldˣ)
    (hf : rationalUnitClass X V (Additive.ofMul f) = D |_ V) :
    ∃ e : Γ(D.sheaf, V), V ≤ D.sheaf.nonvanishingLocus e ∧
      rationalFunctionsEquiv V (AlgebraicGeometry.Scheme.Modules.Hom.app D.sheafι V e) =
        ↑(f⁻¹) := by
  let s : Γ(rationalFunctions X, V) := (rationalFunctionsEquiv V).symm ↑(f⁻¹)
  have hs : s ∈ D.sections V := by
    refine (mem_sections_iff_of_rationalUnitClass_eq le_rfl hf).mpr ⟨1, ?_⟩
    rw [map_one, LinearEquiv.apply_symm_apply, Units.mul_inv]
  let e := sectionMk s hs
  have he : rationalFunctionsEquiv V (AlgebraicGeometry.Scheme.Modules.Hom.app D.sheafι V e) =
      ↑(f⁻¹) := by
    change rationalFunctionsEquiv V s = _
    exact (rationalFunctionsEquiv V).apply_symm_apply _
  refine ⟨e, (AlgebraicGeometry.Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 V)).mpr ?_, he⟩
  intro W j
  simp only [Category.comp_id]
  rcases isEmpty_or_nonempty W with hW | hW
  · have hbot : W = ⊥ := Opens.coe_eq_empty.mp (Set.isEmpty_coe_sort.mp hW)
    have := subsingleton_rationalFunctions W hbot
    have hT : Subsingleton Γ(D.sheaf, W) := (D.sheafι_app_injective W).subsingleton
    have hR : Subsingleton Γ(X, W) := (toRationalFunctions_app_injective W).subsingleton
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  let e' : Γ(D.sheaf, W) := D.sheaf.presheaf.map j.op e
  have he' : rationalFunctionsEquiv W (AlgebraicGeometry.Scheme.Modules.Hom.app D.sheafι W e') =
      ↑(f⁻¹) := by
    change rationalFunctionsEquiv W (AlgebraicGeometry.Scheme.Modules.Hom.app D.sheafι W
      (D.sheaf.presheaf.map j.op e)) = _
    have hn := (AlgebraicGeometry.Scheme.Modules.Hom.mapPresheaf D.sheafι).naturality_apply j.op e
    change AlgebraicGeometry.Scheme.Modules.Hom.app D.sheafι W (D.sheaf.presheaf.map j.op e) =
      (rationalFunctions X).presheaf.map j.op (AlgebraicGeometry.Scheme.Modules.Hom.app D.sheafι V e)
      at hn
    rw [hn, rationalFunctionsEquiv_map, he]
  change Function.Bijective (fun a : Γ(X, W) ↦ a • e')
  constructor
  · intro a b hab
    have hc := congrArg (fun t ↦ rationalFunctionsEquiv W
      (AlgebraicGeometry.Scheme.Modules.Hom.app D.sheafι W t)) hab
    simp only [rationalFunctionsEquiv_section_smul, he'] at hc
    exact X.germToFunctionField_injective W (mul_right_cancel₀ (Units.ne_zero (f⁻¹)) hc)
  · intro t
    have hmem : AlgebraicGeometry.Scheme.Modules.Hom.app D.sheafι W t ∈ D.sections W := t.property
    obtain ⟨a, ha⟩ := (mem_sections_iff_of_rationalUnitClass_eq j.le hf).mp hmem
    refine ⟨a, D.sheafι_app_injective W ((rationalFunctionsEquiv W).injective ?_)⟩
    rw [rationalFunctionsEquiv_section_smul, he', ha, mul_right_comm, Units.mul_inv, one_mul]

/-- The canonical global section of an effective Cartier divisor has nonvanishing open precisely
complementary to the support of its actual ideal sheaf. -/
theorem exists_section_nonvanishing_eq_compl_cartier_support
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    ∃ (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)),
      (L.obj.nonvanishingLocus s : Set X) = (I.support : Set X)ᶜ := by
  let D := hI.toCartierDivisor
  let hD : D.IsEffective := hI.isEffective_toCartierDivisor
  refine ⟨D.toInvertibleSheaf, hD.canonicalSection, ?_⟩
  ext x
  obtain ⟨V, hxV, a, ha, hVa⟩ := (isEffectiveCartier_iff I).mp hI x
  have : Nonempty V.val := ⟨⟨x, hxV⟩⟩
  have ha0 : a ≠ 0 := ha.isLeftRegular.ne_zero
  let f := Units.mk0 (X.germToFunctionField V.val a)
    ((map_ne_zero_iff _ (X.germToFunctionField_injective V.val)).mpr ha0)
  have hf : rationalUnitClass X V.val (Additive.ofMul f) = D |_ V.val :=
    (hI.toCartierDivisor_restrict V ha0 hVa).symm
  obtain ⟨e, heN, he⟩ := exists_cartierEquation_generator f hf
  let j : V.val ⟶ ⊤ := homOfLE le_top
  have hEq : a • e = D.sheaf.presheaf.map j.op hD.canonicalSection := by
    apply D.sheafι_app_injective V.val
    apply (rationalFunctionsEquiv V.val).injective
    rw [rationalFunctionsEquiv_section_smul, he,
      hD.rationalFunctionsEquiv_sheafι_app_map_canonicalSection V.val]
    exact Units.mul_inv f
  have hBasic := AlgebraicGeometry.Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus j
    hD.canonicalSection heN hEq
  change x ∈ D.sheaf.nonvanishingLocus hD.canonicalSection ↔ x ∉ I.support
  rw [← mem_supportSet_iff_mem_support, mem_supportSet_iff_of_mem hxV, hVa,
    AlgebraicGeometry.Scheme.zeroLocus_span, AlgebraicGeometry.Scheme.zeroLocus_singleton,
    Set.mem_compl_iff, not_not, hBasic]
  exact ⟨fun h ↦ ⟨hxV, h⟩, fun h ↦ h.2⟩

#print axioms exists_section_nonvanishing_eq_compl_cartier_support

end
end GonalityDensity
