import TateFiniteAlgebraCompletion
import TatePrincipalCompletionClosure

/-! Integral closure on the completed finite infinity chart. -/

open TauCeti
open scoped TensorProduct

namespace NajmanSupersingular.YOneModel
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u

private theorem isIntegrallyClosedIn_of_compatible_equivalences
    {A B S T : Type*} [CommRing A] [CommRing B] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra B T] (e : A ≃+* B) (f : S ≃+* T)
    (h : ∀ a, f (algebraMap A S a) = algebraMap B T (e a))
    [IsIntegrallyClosedIn A S] : IsIntegrallyClosedIn B T := by
  obtain ⟨hι, hcl⟩ := isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn A S›
  have he : f.symm.toRingHom.comp (algebraMap B T) =
      (algebraMap A S).comp e.symm.toRingHom := by
    ext b
    change f.symm (algebraMap B T b) = algebraMap A S (e.symm b)
    apply f.injective
    rw [RingEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply]
  refine isIntegrallyClosedIn_iff.mpr ⟨fun {x y} hxy ↦ ?_, fun {z} hz ↦ ?_⟩
  · apply e.symm.injective
    apply hι
    calc
      algebraMap A S (e.symm x) = f.symm (algebraMap B T x) := (RingHom.congr_fun he x).symm
      _ = f.symm (algebraMap B T y) := congrArg f.symm hxy
      _ = algebraMap A S (e.symm y) := RingHom.congr_fun he y
  · have hz' := RingHom.IsIntegralElem.map hz f.symm.toRingHom
    rw [he] at hz'
    obtain ⟨a, ha⟩ := hcl (RingHom.IsIntegralElem.of_comp hz')
    refine ⟨e a, ?_⟩
    rw [← h, ha]
    exact f.apply_symm_apply z

/-- Transport relative integral closedness when the chosen denominator is carried to
a unit multiple of the target denominator. -/
theorem isIntegrallyClosedIn_away_of_unit_coordinate
    {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) (b : B) (w : Bˣ) (hw : e a = b * (w : B))
    [IsIntegrallyClosedIn A (Localization.Away a)] :
    IsIntegrallyClosedIn B (Localization.Away b) := by
  let S := Localization.Away a
  let T := Localization.Away b
  have hq : IsLocalization.Away (e a) T := by
    rw [hw]
    exact IsLocalization.Away.mul_of_isUnit b (w : B) (w.isUnit.map (algebraMap B T))
  have hm : (Submonoid.powers a).map e.toMonoidHom = Submonoid.powers (e a) :=
    Submonoid.map_powers e.toMonoidHom a
  let f : S ≃+* T := IsLocalization.ringEquivOfRingEquiv _ _ e hm
  exact isIntegrallyClosedIn_of_compatible_equivalences e f
    (IsLocalization.ringEquivOfRingEquiv_eq hm)

variable {A B : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] (x : A)

local notation "I" => Ideal.span (Set.singleton x)
local notation "A₀" => AdicCompletion I A
local notation "T" => A₀ ⊗[A] B
local notation "t" => algebraMap A B x
local notation "y" => algebraMap A₀ T (algebraMap A A₀ x)

/-- A finite infinity-chart algebra, integrally closed in its principal puncture, remains so
after completing the base at that parameter. -/
theorem finiteCompletionTensor_isIntegrallyClosedIn_away
    (hx : t ∈ nonZeroDivisors B)
    [IsIntegrallyClosedIn B (Localization.Away t)] :
    IsIntegrallyClosedIn T (Localization.Away y) := by
  let J := Ideal.span {t}
  let C := AdicCompletion J B
  have hJ : (I).map (algebraMap A B) = J := by
    change Ideal.map (algebraMap A B) (Ideal.span ({x} : Set A)) =
      Ideal.span ({algebraMap A B x} : Set B)
    rw [Ideal.map_span, Set.image_singleton]
  let e₀ := completionTensorAlgEquiv (B := B) I
  have hid : Ideal.map (AlgEquiv.refl : B ≃ₐ[B] B) ((I).map (algebraMap A B)) = J :=
    (Ideal.map_id _).trans hJ
  let e₁ : AdicCompletion ((I).map (algebraMap A B)) B ≃ₐ[B] C :=
    AdicCompletion.congrₐ (AlgEquiv.refl : B ≃ₐ[B] B) hid
  let e : T ≃+* C := e₀.toRingEquiv.trans e₁.toRingEquiv
  have he : e y = algebraMap B C t := by
    change e₁ (e₀ (AdicCompletion.of I A x ⊗ₜ[A] (1 : B))) = _
    rw [completionTensorAlgEquiv_of_tmul_one]
    exact AdicCompletion.congrₐ_of (AlgEquiv.refl : B ≃ₐ[B] B) _ _
  let M := Submonoid.powers (algebraMap B C t)
  have hM : M.map e.symm.toMonoidHom = Submonoid.powers y := by
    change (Submonoid.powers (algebraMap B C t)).map e.symm.toMonoidHom = _
    rw [Submonoid.map_powers, ← he]
    exact congrArg Submonoid.powers (e.symm_apply_apply y)
  let w : Localization.Away (algebraMap B C t) ≃+* Localization.Away y :=
    IsLocalization.ringEquivOfRingEquiv _ _ e.symm hM
  have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have : IsIntegrallyClosedIn C (Localization.Away (algebraMap B C t)) :=
    isIntegrallyClosedIn_principalCompletion_away t hx
  exact isIntegrallyClosedIn_of_compatible_equivalences e.symm w
    (IsLocalization.ringEquivOfRingEquiv_eq hM)

/-- The completed infinity-chart algebra is the integral closure of the completed base
in the actual localization of the chart away from the inverse-j parameter. -/
theorem finiteCompletionTensor_isIntegralClosure_away
    (hx : t ∈ nonZeroDivisors B)
    [IsIntegrallyClosedIn B (Localization.Away t)] :
    IsIntegralClosure T A₀ (Localization.Away y) := by
  have : Module.Finite A₀ T := Module.Finite.base_change A A₀ B
  have h := finiteCompletionTensor_isIntegrallyClosedIn_away (B := B) x hx
  obtain ⟨hinj, hclosed⟩ := isIntegrallyClosedIn_iff.mp h
  refine ⟨hinj, fun {z} ↦ ⟨?_, ?_⟩⟩
  · intro hz
    exact hclosed (hz.tower_top (A := T))
  · rintro ⟨b, rfl⟩
    exact (IsIntegral.of_finite (R := A₀) b).map (IsScalarTower.toAlgHom A₀ T (Localization.Away y))

#print axioms finiteCompletionTensor_isIntegrallyClosedIn_away
#print axioms finiteCompletionTensor_isIntegralClosure_away

end
end NajmanSupersingular.YOneModel
