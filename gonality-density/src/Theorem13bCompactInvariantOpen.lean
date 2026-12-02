import IgusaAuxiliaryModuliQuotient
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic

/-! # Invariant sections on an affine chart of an affine quotient -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open InvariantQuotient IgusaAuxiliaryModuli

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v
variable {X : Scheme.{u}} [IsAffine X] {H : Type v} [Group H] [Finite H]
  (σ : H →* Aut X)

local notation "Q" => affineSchemeQuotient σ
local notation "q" => affineSchemeQuotientπ σ

private theorem gluedQuotientIso :
    ∃ e : quotient σ ≅ Q,
      projection σ (hasInvariantAffineCover_of_isAffine (σ := σ)) ≫ e.hom = q := by
  let h := hasInvariantAffineCover_of_isAffine (σ := σ)
  let d := InvariantQuotient.desc σ q (affineSchemeQuotientπ_invariant σ)
  have hd : projection σ h ≫ d = q := projection_desc h _ _
  obtain ⟨b, hb, _⟩ := affineSchemeQuotient_universal σ (projection σ h) (asIso_hom_projection h)
  refine ⟨⟨d, b, ?_, ?_⟩, hd⟩
  · apply (cancel_epi (projection σ h)).mp
    rw [← Category.assoc, hd, hb, Category.comp_id]
  · apply (cancel_epi q).mp
    rw [← Category.assoc, hb, hd, Category.comp_id]

/-- Pullback of functions on an affine open of the quotient identifies its
sections with the fixed subring on the affine inverse image. -/
theorem affineQuotient_app_fixed (W : (Q).Opens) (hV : IsAffineOpen (q ⁻¹ᵁ W)) :
    let V := q ⁻¹ᵁ W
    let hVσ : V.IsInvariant σ := fun g ↦ by
      change (σ g).asIso.hom ⁻¹ᵁ q ⁻¹ᵁ W = _
      rw [← Scheme.Hom.comp_preimage, affineSchemeQuotientπ_invariant]
    let := Scheme.sectionsMulSemiringAction σ hVσ
    ∃ e : Γ(Q, W) ≃+* FixedPoints.subring Γ(X, V) H,
      ∀ a, (e a : Γ(X,V)) = (q).app W a := by
  intro V hVσ hact
  let U : InvariantAffineOpens σ := ⟨V, hV, hVσ⟩
  let S := FixedPoints.subring Γ(X,V) H
  let h := hasInvariantAffineCover_of_isAffine (σ := σ)
  obtain ⟨i, hi⟩ := gluedQuotientIso σ
  let j : Spec (.of S) ⟶ Q := chartι σ U ≫ i.hom
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (chartι σ U ≫ i.hom))
  let p := AffineInvariantQuotient.projection Γ(X,V) H
  have hh : hV.fromSpec ≫ q = p ≫ j := by
    change hV.fromSpec ≫ q = (AffineInvariantQuotient.projection Γ(X,V) H ≫ chartι σ U) ≫ i.hom
    rw [← fromSpec_projection h U, Category.assoc, hi]
  have hr : j.opensRange = W := by
    ext z
    change z ∈ Set.range j ↔ z ∈ W
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨t, rfl⟩ := p.surjective y
      have ht : hV.fromSpec t ∈ V := hV.range_fromSpec.le ⟨t, rfl⟩
      change q (hV.fromSpec t) ∈ W at ht
      rwa [show q (hV.fromSpec t) = j (p t) from congrArg (fun m : Spec Γ(X,V) ⟶ Q ↦ m t) hh] at ht
    · intro hz
      obtain ⟨x, rfl⟩ := (q).surjective z
      obtain ⟨t, rfl⟩ := hV.range_fromSpec.ge (show x ∈ V from hz)
      exact ⟨p t, (congrArg (fun m : Spec Γ(X,V) ⟶ Q ↦ m t) hh).symm⟩
  have hp : j ⁻¹ᵁ W = ⊤ := by rw [← hr, Scheme.Hom.preimage_opensRange]
  let b := j.appLE W ⊤ hp.ge
  have hb : IsIso b := by
    have := j.isIso_app W hr.ge
    have hr' : homOfLE hp.ge = eqToHom hp.symm := Subsingleton.elim _ _
    change IsIso (j.app W ≫ (Spec (.of S)).presheaf.map (homOfLE hp.ge).op)
    rw [hr']
    infer_instance
  let e := (asIso (b ≫ (Scheme.ΓSpecIso (.of S)).hom)).commRingCatIsoToRingEquiv
  have hVapp : hV.fromSpec.appLE V ⊤ hV.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(X,V)).inv := by
    rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    have hId : (eqToHom hV.fromSpec_preimage_self).op ≫
        (homOfLE hV.fromSpec_preimage_self.ge).op = 𝟙 _ := Subsingleton.elim _ _
    rw [hId, CategoryTheory.Functor.map_id, Category.comp_id]
  have eq_appLE {f g : Spec Γ(X,V) ⟶ Q} (hfg : f = g)
      (hf : ⊤ ≤ f ⁻¹ᵁ W) (hg : ⊤ ≤ g ⁻¹ᵁ W) :
      f.appLE W ⊤ hf = g.appLE W ⊤ hg := by
    subst g
    rfl
  have hcomm : (q).app W ≫ (Scheme.ΓSpecIso Γ(X,V)).inv = b ≫ p.appTop := by
    rw [← hVapp, ← Scheme.Hom.comp_appLE]
    have h₀ : ⊤ ≤ (p ≫ j) ⁻¹ᵁ W := by
      rw [Scheme.Hom.comp_preimage, hp] <;> exact le_rfl
    refine (eq_appLE hh _ h₀).trans ?_
    have pt : p.appLE ⊤ ⊤ le_rfl = p.appTop := p.appLE_eq_app (U := ⊤)
    exact (Scheme.Hom.appLE_comp_appLE p j W ⊤ ⊤ hp.ge le_rfl).symm.trans
      (congrArg (fun m ↦ j.appLE W ⊤ hp.ge ≫ m) pt)
  refine ⟨e, fun a ↦ ?_⟩
  have he : b ≫ (Scheme.ΓSpecIso (.of S)).hom ≫ CommRingCat.ofHom S.subtype = (q).app W := by
    apply (cancel_mono (Scheme.ΓSpecIso Γ(X,V)).inv).mp
    rw [hcomm, Category.assoc]
    congr 1
    change ((Scheme.ΓSpecIso (.of S)).hom ≫ CommRingCat.ofHom S.subtype) ≫
      (Scheme.ΓSpecIso Γ(X,V)).inv = (Spec.map (CommRingCat.ofHom S.subtype)).appTop
    let m := CommRingCat.ofHom S.subtype
    exact (Category.assoc _ _ _).trans
      ((congrArg ((Scheme.ΓSpecIso (.of S)).hom ≫ ·) (Scheme.ΓSpecIso_inv_naturality m)).trans
        (Iso.hom_inv_id_assoc _ _))
  exact congrArg (fun t : Γ(Q,W) ⟶ Γ(X,V) ↦ t a) he

#print axioms affineQuotient_app_fixed
end
end Theorem13
