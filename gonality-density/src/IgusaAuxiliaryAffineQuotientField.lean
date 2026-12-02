import IgusaAuxiliaryModuliQuotient
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.Galois.Basic

/-! The fraction field of an affine finite-group quotient is the invariant rational field. -/

open AlgebraicGeometry CategoryTheory TauCeti
open AffineInvariantQuotient

namespace IgusaAuxiliaryModuli

noncomputable section

universe u v

variable {X : Scheme.{u}} {G : Type v} [Group G] (σ : G →* Aut X)

section Integral

variable [IsIntegral X]

instance affineSchemeQuotient_integral : IsIntegral (affineSchemeQuotient σ) := by
  let := Scheme.globalSectionsMulSemiringAction σ
  change IsIntegral (Spec (.of (FixedPoints.subring Γ(X, ⊤) G)))
  infer_instance

variable [Finite G] [IsAffine X]

instance affineSchemeQuotientπ_dominant : IsDominant (affineSchemeQuotientπ σ) :=
  ⟨(affineSchemeQuotientπ σ).surjective.denseRange⟩

omit [IsAffine X] in
private theorem functionFieldMap_germ_appTop {Y : Scheme.{u}} [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (r : Γ(Y, ⊤)) :
    f.functionFieldMap (Y.germToFunctionField ⊤ r) = X.germToFunctionField ⊤ (f.appTop r) := by
  have h := f.germToFunctionField_functionFieldMap ⊤
  exact congrArg (fun t : Γ(Y, ⊤) ⟶ X.functionField ↦ t r) h

omit [IsIntegral X] [Finite G] [IsAffine X] in
private theorem affineSchemeQuotientπ_appTop (r : Γ(X, ⊤))
    (hr : letI := Scheme.globalSectionsMulSemiringAction σ; ∀ g : G, g • r = r) :
    ∃ a : Γ(affineSchemeQuotient σ, ⊤), (affineSchemeQuotientπ σ).appTop a = r := by
  let := Scheme.globalSectionsMulSemiringAction σ
  let A := FixedPoints.subring Γ(X, ⊤) G
  let a : A := ⟨r, hr⟩
  let F : CommRingCat.of A ⟶ Γ(X, ⊤) := CommRingCat.ofHom (algebraMap A Γ(X, ⊤))
  refine ⟨(Scheme.ΓSpecIso (.of A)).inv a, ?_⟩
  change (X.toSpecΓ ≫ Spec.map F).appTop ((Scheme.ΓSpecIso (.of A)).inv a) = r
  rw [Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, Scheme.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

/-- Pullback from the affine quotient has image exactly the rational functions fixed by
all the original scheme automorphisms. -/
theorem mem_range_affineSchemeQuotientπ_functionFieldMap (z : X.functionField) :
    z ∈ Set.range (affineSchemeQuotientπ σ).functionFieldMap.hom ↔
      ∀ g : G, (σ g⁻¹).asIso.hom.functionFieldMap z = z := by
  let := Scheme.globalSectionsMulSemiringAction σ
  let q := affineSchemeQuotientπ σ
  constructor
  · rintro ⟨w, rfl⟩ g
    change (σ g⁻¹).asIso.hom.functionFieldMap (q.functionFieldMap w) = q.functionFieldMap w
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp]
    dsimp only [q]
    simp only [affineSchemeQuotientπ_invariant]
  · intro hz
    let j := X.germToFunctionField ⊤
    have hj : Function.Injective j := X.germToFunctionField_injective ⊤
    have := functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective Γ(X, ⊤) z
    change j a / j b = z at hab
    have hb₀ : b ≠ 0 := nonZeroDivisors.ne_zero hb
    let : Fintype G := Fintype.ofFinite G
    let D : Γ(X, ⊤) := ∏ g : G, g • b
    have hD (g : G) : g • D = D := Finset.smul_prod_perm b g
    have hD₀ : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ by
      exact (smul_ne_zero_iff_ne g).mpr hb₀
    have hbD : b ∣ D := by
      simpa only [one_smul] using
        Finset.dvd_prod_of_mem (fun g : G ↦ g • b) (Finset.mem_univ (1 : G))
    obtain ⟨c, hc⟩ := hbD
    let C := a * c
    have hjb : j b ≠ 0 := by
      simpa only [map_zero] using hj.ne hb₀
    have hjD : j D ≠ 0 := by
      simpa only [map_zero] using hj.ne hD₀
    have he : j C = z * j D := by
      have ha := (div_eq_iff hjb).mp hab
      change j (a * c) = _
      rw [hc, map_mul, map_mul, ← mul_assoc, ← ha]
    have hcomm (g : G) (r : Γ(X, ⊤)) :
        (σ g⁻¹).asIso.hom.functionFieldMap (j r) = j (g • r) :=
      functionFieldMap_germ_appTop (σ g⁻¹).asIso.hom r
    have hC (g : G) : g • C = C := by
      apply hj
      rw [← hcomm, he, map_mul, hz, hcomm, hD]
    obtain ⟨C', hC'⟩ := affineSchemeQuotientπ_appTop σ C hC
    obtain ⟨D', hD'⟩ := affineSchemeQuotientπ_appTop σ D hD
    refine ⟨(affineSchemeQuotient σ).germToFunctionField ⊤ C' /
      (affineSchemeQuotient σ).germToFunctionField ⊤ D', ?_⟩
    change q.functionFieldMap (_ / _) = z
    rw [map_div₀, functionFieldMap_germ_appTop, functionFieldMap_germ_appTop, hC', hD']
    exact (div_eq_iff hjD).mpr he

section BaseField

variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
    [(affineSchemeQuotient σ).Over (Spec (.of K))]
    [(affineSchemeQuotientπ σ).IsOver (Spec (.of K))]

/-- Over a ground field, pullback from the affine quotient has image the fixed
intermediate field of the induced field automorphisms. -/
theorem affineSchemeQuotientπ_fieldRange (ρ : G →* (X.functionField ≃ₐ[K] X.functionField))
    (hρ : ∀ (g : G) (z : X.functionField), ρ g z = (σ g⁻¹).asIso.hom.functionFieldMap z) :
    ((affineSchemeQuotientπ σ).functionFieldAlgHom K).fieldRange =
      IntermediateField.fixedField ρ.range := by
  ext z
  change z ∈ Set.range (affineSchemeQuotientπ σ).functionFieldMap.hom ↔ _
  rw [mem_range_affineSchemeQuotientπ_functionFieldMap σ, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h
    rintro _ ⟨g, rfl⟩
    exact (hρ g z).trans (h g)
  · intro h g
    exact (hρ g z).symm.trans (h _ ⟨g, rfl⟩)

/-- The affine quotient field is identified with the invariant field by the
actual pullback of rational functions. -/
def affineSchemeQuotientFunctionFieldEquiv (ρ : G →* (X.functionField ≃ₐ[K] X.functionField))
    (hρ : ∀ (g : G) (z : X.functionField), ρ g z = (σ g⁻¹).asIso.hom.functionFieldMap z) :
    (affineSchemeQuotient σ).functionField ≃ₐ[K] IntermediateField.fixedField ρ.range := by
  let j := (affineSchemeQuotientπ σ).functionFieldAlgHom K
  exact (AlgEquiv.ofInjective j j.injective).trans
    (IntermediateField.equivOfEq (affineSchemeQuotientπ_fieldRange σ ρ hρ))

end BaseField

end Integral

#print axioms mem_range_affineSchemeQuotientπ_functionFieldMap
#print axioms affineSchemeQuotientπ_fieldRange
#print axioms affineSchemeQuotientFunctionFieldEquiv

end

end IgusaAuxiliaryModuli
