import TauCeti.RingTheory.Invariant.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Integral closure and fixed rings of affine normalization charts -/

namespace Theorem13
noncomputable section

variable {R A B H : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Group H] [MulSemiringAction H B]
  [SMulCommClass H R B]

/-- Integral closure in the invariant subring identifies with the invariant
subring of the integral closure, compatibly with the normalization inclusions. -/
theorem exists_equiv_integralClosure_fixed
    (f : A →ₐ[R] B) (hf : Function.Injective f)
    (hfix : ∀ b : B, (∀ h : H, h • b = b) ↔ b ∈ Set.range f) :
    ∃ e : integralClosure R A ≃+* FixedPoints.subring (integralClosure R B) H,
      ∀ a, ((e a : integralClosure R B) : B) = f (a : A) := by
  let g := f.mapIntegralClosure
  have hg (a : integralClosure R A) : g a ∈ FixedPoints.subring (integralClosure R B) H :=
    FixedPoints.mem_subring.mpr fun h ↦
      Subtype.ext ((hfix (f a)).mpr ⟨a, rfl⟩ h)
  let k := g.toRingHom.codRestrict _ hg
  have hk : Function.Bijective k := by
    refine ⟨?_, ?_⟩
    · intro a b e
      have ee := congrArg (fun x : FixedPoints.subring (integralClosure R B) H ↦
        ((x : integralClosure R B) : B)) e
      change f (a : A) = f (b : A) at ee
      exact Subtype.ext (hf ee)
    · intro b
      obtain ⟨a, ha⟩ := (hfix (b : B)).mp (fun h ↦ congrArg Subtype.val (b.property h))
      have hai : IsIntegral R a := (isIntegral_algHom_iff f hf).mp (ha.symm ▸ (b : integralClosure R B).property)
      exact ⟨⟨a, hai⟩, Subtype.ext (Subtype.ext ha)⟩
  exact ⟨RingEquiv.ofBijective k hk, fun _ ↦ rfl⟩

#print axioms exists_equiv_integralClosure_fixed
end
end Theorem13
