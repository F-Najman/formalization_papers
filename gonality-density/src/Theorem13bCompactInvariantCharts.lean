import Theorem13bCompactInvariantCore
import Theorem13bCompactInvariantOpen
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-! # The affine normalization charts of an arithmetic invariant quotient -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open IgusaAuxiliaryModuli

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v

section Chart
variable {X J : Scheme.{u}} (f : X ⟶ J) [QuasiCompact f] [QuasiSeparated f]
  {R : Type u} [CommRing R] (b : J ⟶ Spec (.of R)) (U : J.affineOpens)

/-- The structural map of a normalization chart is given by the coefficient
map into the sections of the base chart and its integral closure. -/
theorem normalizationChart_over :
    let := b.sectionsAlgebra U.val
    let := (f.app U.val).hom.toAlgebra
    f.normalizationOpenCover.f U ≫ f.fromNormalization ≫ b =
      Spec.map (CommRingCat.ofHom
        ((algebraMap Γ(J,U.val) (integralClosure Γ(J,U.val) Γ(X,f ⁻¹ᵁ U.val))).comp
        (algebraMap R Γ(J,U.val)))) := by
  intro
  intro
  rw [← Category.assoc, f.ι_fromNormalization, Category.assoc, b.fromSpec_toSpec U.property,
    ← Spec.map_comp] <;> rfl

end Chart

section Fixed
variable {X J : Scheme.{u}} [IsAffine X] {H : Type v} [Group H] [Finite H]
  (σ : H →* Aut X)
local notation "Q" => affineSchemeQuotient σ
local notation "q" => affineSchemeQuotientπ σ

/-- The arithmetic normalization charts of an affine invariant quotient are
the fixed rings of the corresponding normalization charts upstairs. -/
theorem quotientNormalization_chart_fixed (c : Q ⟶ J) [IsAffineHom (q ≫ c)] (U : J.affineOpens) :
    let W := c ⁻¹ᵁ U.val
    let V := (q ≫ c) ⁻¹ᵁ U.val
    let hV : V.IsInvariant σ := fun g ↦ by
      change (σ g).asIso.hom ⁻¹ᵁ (q ≫ c) ⁻¹ᵁ U.val = _
      rw [← Scheme.Hom.comp_preimage, ← Category.assoc, affineSchemeQuotientπ_invariant]
    let := Scheme.sectionsMulSemiringAction σ hV
    let := (c.app U.val).hom.toAlgebra
    let := ((q ≫ c).app U.val).hom.toAlgebra
    ∃ (h : SMulCommClass H Γ(J,U.val) Γ(X,V)),
      ∃ e : integralClosure Γ(J,U.val) Γ(Q,W) ≃+*
          FixedPoints.subring (integralClosure Γ(J,U.val) Γ(X,V)) H,
        ∀ x : Γ(J,U.val),
          ((e (algebraMap Γ(J,U.val) (integralClosure Γ(J,U.val) Γ(Q,W)) x) :
            integralClosure Γ(J,U.val) Γ(X,V)) : Γ(X,V)) = ((q ≫ c).app U.val).hom x := by
  intro W V hV hact aW aV
  have ha : IsAffineOpen (q ⁻¹ᵁ W) := U.property.preimage (q ≫ c)
  obtain ⟨e, he⟩ := affineQuotient_app_fixed σ W ha
  let i : Γ(Q,W) ⟶ Γ(X,V) := (q).app W
  have hi : Function.Injective i.hom := fun x y h ↦
    e.injective (Subtype.ext ((he x).trans (h.trans (he y).symm)))
  have hcomm : c.app U.val ≫ i = (q ≫ c).app U.val := rfl
  have hfix (x : Γ(X,V)) : (∀ g : H, g • x = x) ↔ x ∈ Set.range i.hom := by
    change (∀ g : H, g • x = x) ↔ x ∈ Set.range ((q).app W).hom
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      exact ⟨y, (he y).symm.trans (congrArg Subtype.val hy)⟩
    · rintro ⟨y, rfl⟩ g
      rw [← he]
      exact (e y).property g
  let φ : Γ(Q,W) →ₐ[Γ(J,U.val)] Γ(X,V) :=
    { toRingHom := i.hom
      commutes' := fun r ↦ congrArg (fun m : Γ(J,U.val) ⟶ Γ(X,V) ↦ m r) hcomm }
  have hsmul : SMulCommClass H Γ(J,U.val) Γ(X,V) := ⟨fun g r x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    rw [(hfix (algebraMap Γ(J,U.val) Γ(X,V) r)).mpr
      ⟨algebraMap Γ(J,U.val) Γ(Q,W) r, φ.commutes r⟩ g]⟩
  refine ⟨hsmul, ?_⟩
  obtain ⟨d, hd⟩ := exists_equiv_integralClosure_fixed φ hi hfix
  refine ⟨d, fun r ↦ ?_⟩
  exact (hd (algebraMap Γ(J,U.val) (integralClosure Γ(J,U.val) Γ(Q,W)) r)).trans (φ.commutes r)

#print axioms normalizationChart_over
#print axioms quotientNormalization_chart_fixed
end Fixed
end
end Theorem13
