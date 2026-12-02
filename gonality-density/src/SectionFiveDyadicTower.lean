import SectionFiveExtension
import SectionFiveForgetfulOpen
import DensityModularTheorem15Unconditional
import DensityTheorem15ModelComparison

/-! # The finite flat level-lowering map and sporadic lifts on the dyadic tower -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open RationalYOneCompactification SporadicIsogenyDescent GonalityIsogenyClass
open NajmanSupersingular.YOneModel SectionFiveForgetfulOpen

namespace SectionFive
noncomputable section

private theorem four_le_mul (M d : ℕ) (hM : 4 ≤ M) (hd : 0 < d) : 4 ≤ M*d := by
  nlinarith

private theorem hasCompactForgetful (M d : ℕ) (hM : 4 ≤ M) (hd : 0 < d) :
    ∃! F : curve (M*d) (four_le_mul M d hM hd) ⟶ curve M hM,
      inclusion (M*d) (four_le_mul M d hM hd) ≫ F = forgetful M d hM hd ≫ inclusion M hM ∧
      F ≫ (curve M hM ↘ Spec (.of ℚ)) = (curve (M*d) (four_le_mul M d hM hd) ↘ Spec (.of ℚ)) ∧
      IsDominant F ∧ IsFinite F ∧ Flat F :=
  @exists_finite_flat_extension (M*d) M (four_le_mul M d hM hd) hM (forgetful M d hM hd)
    (@forgetful_isDominant M d hM hd (rationalOpenIntegral _ (four_le_mul M d hM hd))
      (rationalOpenIntegral M hM)) (forgetful_over M d hM hd)

/-- The map of smooth proper rational curves induced by multiplying the marking by `d`. -/
def forgetLevel (M d : ℕ) (hM : 4 ≤ M) (hd : 0 < d) :
    curve (M*d) (four_le_mul M d hM hd) ⟶ curve M hM :=
  (hasCompactForgetful M d hM hd).exists.choose

variable {M d : ℕ} (hM : 4 ≤ M) (hd : 0 < d)

@[reassoc] theorem inclusion_forgetLevel :
    inclusion (M*d) (four_le_mul M d hM hd) ≫ forgetLevel M d hM hd =
      forgetful M d hM hd ≫ inclusion M hM := (hasCompactForgetful M d hM hd).exists.choose_spec.1

@[reassoc] theorem forgetLevel_over :
    forgetLevel M d hM hd ≫ (curve M hM ↘ Spec (.of ℚ)) =
      (curve (M*d) (four_le_mul M d hM hd) ↘ Spec (.of ℚ)) :=
  (hasCompactForgetful M d hM hd).exists.choose_spec.2.1

instance : IsDominant (forgetLevel M d hM hd) := (hasCompactForgetful M d hM hd).exists.choose_spec.2.2.1
instance : IsFinite (forgetLevel M d hM hd) := (hasCompactForgetful M d hM hd).exists.choose_spec.2.2.2.1
instance : Flat (forgetLevel M d hM hd) := (hasCompactForgetful M d hM hd).exists.choose_spec.2.2.2.2

/-- Every point over a closed point of the lower-level curve is closed. -/
theorem closed_of_forgetLevel_closed (y : curve (M*d) (four_le_mul M d hM hd))
    (hclosed : IsClosed ({forgetLevel M d hM hd y} : Set (curve M hM))) :
    IsClosed ({y} : Set (curve (M*d) (four_le_mul M d hM hd))) := by
  apply Scheme.isClosed_singleton_of_ne_genericPoint (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℚ).le
  intro he
  rw [he, (forgetLevel M d hM hd).genericPoint_eq_of_isDominant] at hclosed
  obtain ⟨a,b,hab⟩ := @exists_pair_ne _ (Scheme.IsCurveOver.nontrivial ℚ (curve M hM))
  have hh (t : curve M hM) : t = genericPoint _ :=
    (genericPoint_specializes t).mem_closed hclosed rfl
  exact hab ((hh a).trans (hh b).symm)

/-- Proposition 5.1 on the normalized modular curves, from the degree formula
and the density bound at the upper level. -/
theorem sporadic_lift_of_degree_and_density
    (ell D₁ D₂ : ℕ) (hD : 0 < D₂)
    (degree : Module.finrank (forgetLevel M d hM hd).functionFieldMap.hom.fieldRange
      (curve (M*d) (four_le_mul M d hM hd)).functionField * D₁ = D₂)
    (density : SporadicLifts.DensityBound (curve (M*d) (four_le_mul M d hM hd) ↘ Spec (.of ℚ))
      ((ell-1)*D₂) (12*(ell+1)^2))
    (y : curve (M*d) (four_le_mul M d hM hd))
    (hc : IsClosed ({forgetLevel M d hM hd y} : Set (curve M hM)))
    (hx : (12*(ell+1)^2) * (curve M hM ↘ Spec (.of ℚ)).residueDegree (forgetLevel M d hM hd y) <
      (ell-1)*D₁) :
    SporadicLifts.IsSporadic (curve (M*d) (four_le_mul M d hM hd) ↘ Spec (.of ℚ)) y := by
  rw [← forgetLevel_over hM hd] at density ⊢
  exact SporadicLifts.proposition5_1 _ _ hD degree density (closed_of_forgetLevel_closed hM hd y hc) hx

/-- Along a finite level map, a degree bound for all points above a lower-level
point transfers finiteness of the bounded-degree sets down the tower. -/
theorem density_descends_forgetLevel
    (r a c : ℕ) (hr : 0 < r)
    (degree : Module.finrank (forgetLevel M d hM hd).functionFieldMap.hom.fieldRange
      (curve (M*d) (four_le_mul M d hM hd)).functionField ≤ r)
    (density : SporadicLifts.DensityBound (curve (M*d) (four_le_mul M d hM hd) ↘ Spec (.of ℚ))
      (r*a) c) : SporadicLifts.DensityBound (curve M hM ↘ Spec (.of ℚ)) a c := by
  let f := forgetLevel M d hM hd
  let g := curve M hM ↘ Spec (.of ℚ)
  let q := curve (M*d) (four_le_mul M d hM hd) ↘ Spec (.of ℚ)
  have surj := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  intro t ht
  let S := ⋃ i ∈ (↑(Finset.range (r*t+1)) : Set ℕ), SporadicLifts.pointsOfDegree q i
  have hS : S.Finite := (Finset.range _).finite_toSet.biUnion fun i hi ↦ by
    have H : i ≤ r*t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    apply density i
    calc
      c*i ≤ c*(r*t) := Nat.mul_le_mul_left _ H
      _ = r*(c*t) := by ac_rfl
      _ < r*a := Nat.mul_lt_mul_of_pos_left ht hr
  apply (hS.image f).subset
  intro x hx
  obtain ⟨y,rfl⟩ := surj.1 x
  obtain ⟨hc,he⟩ := hx
  have hy : q.residueDegree y ≤ r*t := by
    have h := SporadicLifts.lift_degree_le g f y
    change (f ≫ g).residueDegree y ≤ _ at h
    rw [show f ≫ g = q from forgetLevel_over hM hd, he] at h
    exact h.trans (Nat.mul_le_mul_right _ degree)
  exact ⟨y,Set.mem_iUnion.mpr ⟨q.residueDegree y, Set.mem_iUnion.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hy), closed_of_forgetLevel_closed hM hd y hc, rfl⟩⟩, rfl⟩

private theorem four_le_37 : 4 ≤ 37 := by decide

abbrev dyadicForget (n : ℕ) := forgetLevel 37 (2^(n+1)) (by decide) (by positivity)
abbrev dyadicCurve (n : ℕ) := curve (level n) (four_le_level n)

theorem dyadic_densityBound (n : ℕ) :
    SporadicLifts.DensityBound (dyadicCurve n ↘ Spec (.of ℚ)) (684*(3*4^n)) 96 := by
  obtain ⟨_,e,_,h⟩ := exists_theorem15_smoothCompletionIso n
  let q := densityModularThreeGenericStructure n
  have : IsProper q := by
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip (densityModularThreeStructure_smooth_proper n).2
  have := LocallyOfFiniteType.jacobsonSpace q
  have hbd : (Set.range e.hom)ᶜ.Finite := by simp
  rw [← h]
  exact (SporadicCompactification.densityBound_openImmersion_iff q e.hom hbd _ _).mpr
    (densityModularThreeGeneric_densityBound n)

/-- An upper bound for the generic degree suffices for every lift over a degree-six closed point. -/
theorem dyadic_lifts_sporadic_of_degree_le (n : ℕ)
    (hdeg : Module.finrank (dyadicForget n).functionFieldMap.hom.fieldRange
      (dyadicCurve n).functionField ≤ 3*4^n) (y : dyadicCurve n)
    (hclosed : IsClosed ({dyadicForget n y} : Set (curve 37 four_le_37)))
    (hsix : (curve 37 four_le_37 ↘ Spec (.of ℚ)).residueDegree (dyadicForget n y) = 6) :
    SporadicLifts.IsSporadic (dyadicCurve n ↘ Spec (.of ℚ)) y := by
  let f := dyadicForget n
  let g := curve 37 four_le_37 ↘ Spec (.of ℚ)
  have hy := closed_of_forgetLevel_closed four_le_37 (by positivity : 0 < 2^(n+1)) y hclosed
  have hb := SporadicLifts.lift_degree_le g f y
  rw [show f ≫ g = _ from forgetLevel_over (by decide : 4 ≤ 37) (by positivity : 0 < 2^(n+1)), hsix] at hb
  apply SporadicLifts.isSporadic_of_densityBound _ (dyadic_densityBound n) hy
  have hp : 0 < 4^n := by positivity
  nlinarith [Nat.mul_le_mul_right 6 hdeg]

end
end SectionFive

#print axioms SectionFive.inclusion_forgetLevel
#print axioms SectionFive.dyadic_lifts_sporadic_of_degree_le
