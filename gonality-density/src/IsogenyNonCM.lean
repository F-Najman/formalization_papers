import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Non-CM along elliptic isogenies

The degree of the conjugate of an endomorphism by an isogeny and its dual
shows that if the conjugate is an integer, the degree of the isogeny divides
that integer. This gives an integral endomorphism on the other side.
-/

namespace GonalityIsogenyClass

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F]
variable {W V : WeierstrassCurve F} [W.IsElliptic] [V.IsElliptic]

/-- An isogeny preserves the property that every endomorphism over the base
field is multiplication by an integer. -/
theorem intCast_surjective_of_isogeny (φ : Isogeny W.toAffine V.toAffine)
    (hW : Function.Surjective ((↑) : ℤ → Hom W.toAffine W.toAffine)) :
    Function.Surjective ((↑) : ℤ → Hom V.toAffine V.toAffine) := by
  intro f
  let u := Hom.ofIsogeny φ
  let m := u.degree
  have hm : m ≠ 0 := fun h ↦ (Hom.ofIsogeny_ne_zero φ) ((Hom.degree_eq_zero_iff u).1 h)
  obtain ⟨a, ha⟩ := hW (u.dual.comp (f.comp u))
  have hdegree : a.natAbs ^ 2 = m ^ 2 * f.degree := by
    have h := congrArg Hom.degree ha
    rw [← zsmul_one, Hom.one_def, Hom.degree_zsmul, Hom.degree_id, mul_one,
      Hom.degree_comp, Hom.degree_dual, Hom.degree_comp] at h
    calc
      a.natAbs ^ 2 = m * (f.degree * m) := h
      _ = m ^ 2 * f.degree := by rw [pow_two]; ac_rfl
  have habs : m ∣ a.natAbs :=
    (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp ⟨f.degree, hdegree⟩
  have hdiv : (m : ℤ) ∣ a := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact habs
  obtain ⟨b, hb⟩ := hdiv
  have hscalar : u.dual.comp ((b : Hom V.toAffine V.toAffine).comp u) =
      (a : Hom W.toAffine W.toAffine) := by
    rw [← zsmul_one b, Hom.one_def, Hom.zsmul_comp, Hom.id_comp,
      Hom.comp_zsmul, Hom.dual_comp_self, ← natCast_zsmul, smul_smul,
      mul_comm, ← hb, ← Hom.one_def, zsmul_one]
  have hzero : u.dual.comp ((f - (b : Hom V.toAffine V.toAffine)).comp u) = 0 := by
    rw [Hom.sub_comp, Hom.comp_sub, hscalar, ← ha, sub_self]
  have hzeroDegree := congrArg Hom.degree hzero
  rw [Hom.degree_comp, Hom.degree_comp, Hom.degree_dual, Hom.degree_zero] at hzeroDegree
  have hdiff : (f - (b : Hom V.toAffine V.toAffine)).degree = 0 := by
    have hproduct := (mul_eq_zero.mp hzeroDegree).resolve_left hm
    exact (mul_eq_zero.mp hproduct).resolve_right hm
  exact ⟨b, (sub_eq_zero.mp ((Hom.degree_eq_zero_iff _).mp hdiff)).symm⟩

/-- Geometric complex multiplication is invariant under isogeny. -/
theorem hasGeometricCM_iff_of_isogeny (φ : Isogeny W.toAffine V.toAffine) :
    W.HasGeometricCM ↔ V.HasGeometricCM := by
  classical
  have forward {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
      (ψ : Isogeny A.toAffine B.toAffine) (hA : ¬A.HasGeometricCM) :
      ¬B.HasGeometricCM := by
    rw [WeierstrassCurve.hasGeometricCM_iff] at hA ⊢
    push Not at hA ⊢
    exact intCast_surjective_of_isogeny
      (ψ.map (algebraMap F (SeparableClosure F))) hA
  exact ⟨fun hW ↦ by
    by_contra hV
    exact forward φ.dual hV hW, fun hV ↦ by
    by_contra hW
    exact forward φ hW hV⟩

section BaseChange

variable {L : Type*} [Field L]

/-- If every endomorphism after extension of scalars is an integer, the same
holds before extension of scalars. -/
theorem intCast_surjective_of_map (f : F →+* L)
    (h : Function.Surjective ((↑) : ℤ → Hom (W.map f).toAffine (W.map f).toAffine)) :
    Function.Surjective ((↑) : ℤ → Hom W.toAffine W.toAffine) := by
  intro e
  obtain ⟨n, hn⟩ := h (Hom.mapRingHom f e)
  refine ⟨n, Hom.map_injective f ?_⟩
  change Hom.mapRingHom f (n : Hom W.toAffine W.toAffine) = Hom.mapRingHom f e
  rw [map_intCast]
  exact hn

/-- An algebraic extension of the ground field in characteristic zero
preserves geometric non-CM. -/
theorem not_hasGeometricCM_map_of_isAlgebraic [CharZero F] [Algebra F L]
    [Algebra.IsAlgebraic F L] (h : ¬W.HasGeometricCM) :
    ¬(W.map (algebraMap F L)).HasGeometricCM := by
  let M := SeparableClosure L
  let N := SeparableClosure F
  let : Algebra F M := Algebra.compHom M (algebraMap F L)
  let : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.IsAlgebraic F M := Algebra.IsAlgebraic.trans F L M
  let i : M →ₐ[F] N := IsAlgClosed.lift
  rw [WeierstrassCurve.hasGeometricCM_iff] at h ⊢
  push Not at h ⊢
  let V := (W.map (algebraMap F L)).map (algebraMap L M)
  change Function.Surjective ((↑) : ℤ → Hom V.toAffine V.toAffine)
  have hV : V.map i.toRingHom = W.map (algebraMap F N) := by
    change ((W.map (algebraMap F L)).map (algebraMap L M)).map i.toRingHom = _
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, RingHom.comp_assoc,
      ← show algebraMap F M = (algebraMap L M).comp (algebraMap F L) from rfl]
    exact congrArg W.map i.comp_algebraMap
  apply intCast_surjective_of_map i.toRingHom
  have hall : ∀ (_ : (W.map (algebraMap F N)).IsElliptic),
      Function.Surjective ((↑) : ℤ → Hom (W.map (algebraMap F N)).toAffine
        (W.map (algebraMap F N)).toAffine) := fun _ ↦ h
  rw [← hV] at hall
  exact hall inferInstance

end BaseChange

#print axioms intCast_surjective_of_map
#print axioms not_hasGeometricCM_map_of_isAlgebraic
#print axioms intCast_surjective_of_isogeny
#print axioms hasGeometricCM_iff_of_isogeny

end GonalityIsogenyClass
