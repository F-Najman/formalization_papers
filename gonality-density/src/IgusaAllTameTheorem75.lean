import IgusaAuxiliaryAffineCurve
import TauCeti.AlgebraicGeometry.Curves.Smooth

/-! # Theorem 7.5 for every tame level, including levels one and two -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaGonality IgusaMarkedTower IgusaTameCuspInertia IgusaAuxiliaryCurve
namespace IgusaAllTame
noncomputable section

/-- At the two nonfine levels use level five in characteristic two and level four
in odd characteristic. Fine levels can serve as their own rigidification. -/
def presentationLevel (p N : ℕ) := if 3 ≤ N then N else if p = 2 then 5 else 4

/-- Both canonical small-level presentations have level at least four. -/
theorem four_le_presentationLevel_of_small {p N : ℕ} (h : N ≤ 2) :
    4 ≤ presentationLevel p N := by
  unfold presentationLevel
  split_ifs <;> omega

private theorem level_data {p N : ℕ} (hp : p.Prime) (hN : 0 < N) (ht : ¬ p ∣ N) :
    3 ≤ presentationLevel p N ∧ N ∣ presentationLevel p N ∧ ¬ p ∣ presentationLevel p N := by
  by_cases hf : 3 ≤ N
  · simpa [presentationLevel, hf] using And.intro hf (And.intro (dvd_refl N) ht)
  · have hs : N = 1 ∨ N = 2 := by omega
    rcases hs with rfl | rfl
    · by_cases he : p = 2
      · subst p; decide
      · simp [presentationLevel, he]
        intro h
        have hn : ¬ p ∣ 2 := fun t => he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp t)
        exact ((hp.dvd_mul).mp (show p ∣ 2*2 from h)).elim hn hn
    · have he : p ≠ 2 := fun h => ht (by rw [h])
      simp only [presentationLevel, show ¬ 3 ≤ 2 by decide, ↓reduceIte, he]
      exact ⟨by decide,by decide,fun h => ((Nat.Prime.dvd_mul hp).mp (show p ∣ 2*2 from h)).elim ht ht⟩

private theorem mark_exists (K : Type) [Field K] [IsAlgClosed K] (p M : ℕ)
    [Fact p.Prime] [CharP K p] [NeZero M] (hM : (M : K) ≠ 0) (h3 : 3 ≤ M) :
    Nonempty (Mark K p M) := by
  let : NeZero (M : K) := ⟨hM⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K M
  let η := hζ.toRootsOfUnity
  have hη : IsPrimitiveRoot ((η : Kˣ) : K) M := by
    change IsPrimitiveRoot (((hζ.toRootsOfUnity : rootsOfUnity M K) : Kˣ) : K) M
    rwa [hζ.val_toRootsOfUnity_coe]
  obtain ⟨T,_⟩ := exists_mark_on_component (p := p) hM h3 (cuspMarkPoint K M η hη hM)
  exact ⟨T⟩

variable (K : Type) [Field K] [IsAlgClosed K] (p N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 0 < N) (ht : ¬ p ∣ N)

private abbrev aux := presentationLevel p N
private local instance auxNeZero : NeZero (aux p N) :=
  ⟨by unfold aux presentationLevel; split_ifs <;> omega⟩

/-- A marked fine component for the chosen presentation. -/
def presentationMark : Mark K p (aux p N) := by
  have hd := level_data (Fact.out : p.Prime) hN ht
  exact (mark_exists K p _ ((not_congr (CharP.cast_eq_zero_iff K p _)).mpr hd.2.2) hd.1).some

/-- The smooth proper quotient curve presented by the selected fine component and
the full inverse image of the specified subgroup. -/
def modularQuotient (e : ℕ) (H : Subgroup (LevelGroup p e N)) : RegularProperCurveCat K :=
  quotientCurve (presentationMark K p N hN ht) (level_data (Fact.out : p.Prime) hN ht).2.1 e H

/-- The categorical affine quotient of the noncuspidal fine modular chart. -/
abbrev modularAffineQuotient (e : ℕ) (H : Subgroup (LevelGroup p e N)) : Scheme :=
  affineQuotient (presentationMark K p N hN ht) (level_data (Fact.out : p.Prime) hN ht).2.1 e H

/-- The proper curve used in Theorem 7.5 is a model of the function field of
the categorical quotient of the affine modular chart. -/
def modularQuotientAffineFieldEquiv (e : ℕ) (H : Subgroup (LevelGroup p e N)) :
    (modularQuotient K p N hN ht e H).toScheme.functionField ≃ₐ[K]
      (modularAffineQuotient K p N hN ht e H).functionField :=
  properAffineFunctionFieldEquiv _ _ e H

/-- At exponent zero the functions on the proper quotient are precisely the
invariants of the descended small-level action, up to K-algebra equivalence. -/
def tameFunctionFieldEquiv (H : Subgroup (LevelGroup p 0 N)) :
    (modularQuotient K p N hN ht 0 H).toScheme.functionField ≃ₐ[K]
      IntermediateField.fixedField
        (H.map ((presentationMark K p N hN ht).auxiliaryTameAction
          (level_data (Fact.out : p.Prime) hN ht).2.1)) :=
  (quotientCurveFunctionField _ _ 0 H).trans
    ((presentationMark K p N hN ht).auxiliaryTameFixedEquiv _ H).symm

/-- At positive exponent this identifies the rational functions with the
invariants for the descended joint action on the primitive Igusa field. -/
def positiveFunctionFieldEquiv (n : ℕ) (H : Subgroup (LevelGroup p (n+1) N)) :
    (modularQuotient K p N hN ht (n+1) H).toScheme.functionField ≃ₐ[K]
      IntermediateField.fixedField
        (H.map ((presentationMark K p N hN ht).auxiliaryPositiveAction
          (level_data (Fact.out : p.Prime) hN ht).2.1 n)) :=
  (quotientCurveFunctionField _ _ (n+1) H).trans
    ((presentationMark K p N hN ht).auxiliaryPositiveFixedEquiv _ n H).symm

/-- Any fine presentation of the retained tame level one or two gives this same
proper quotient curve up to isomorphism over the ground field. -/
def auxiliaryCurveIso {M : ℕ} [NeZero M] (T : Mark K p M) (hNM : N ∣ M) (hsmall : N ≤ 2)
    (e : ℕ) (H : Subgroup (LevelGroup p e N)) :
    modularQuotient K p N hN ht e H ≅ quotientCurve T hNM e H :=
  small_presentation_iso (presentationMark K p N hN ht)
    (level_data (Fact.out : p.Prime) hN ht).2.1 T hNM hN hsmall e H

theorem modularQuotient_smooth (e : ℕ) (H : Subgroup (LevelGroup p e N)) :
    SmoothOfRelativeDimension 1 ((modularQuotient K p N hN ht e H).toScheme ↘ Spec (.of K)) :=
  Scheme.IsCurveOver.smoothOfRelativeDimension_one_of_perfectField K _

theorem modularQuotient_projective (e : ℕ) (H : Subgroup (LevelGroup p e N)) :
    (modularQuotient K p N hN ht e H).toScheme.IsProjectiveOver K :=
  inferInstanceAs ((RegularProjectiveCurveCat.ofRegularProperCurveCat
    (modularQuotient K p N hN ht e H)).toScheme.IsProjectiveOver K)

/-- Theorem 7.5 at any tame level and any Igusa exponent. -/
theorem theorem_7_5 (e : ℕ) (H : Subgroup (LevelGroup p e N)) (hH : diagonalSign p e N ∈ H) :
    (p-1)*H.index ≤ 12*(p^2+1)*gonality K (modularQuotient K p N hN ht e H).toScheme.functionField :=
  presentation_bound (presentationMark K p N hN ht) (level_data (Fact.out : p.Prime) hN ht).2.1 e H hH

/-- The geometric gonality bound with the rational constant printed in Theorem 7.5. -/
theorem theorem_7_5_rational (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hH : diagonalSign p e N ∈ H) :
    ((p : ℚ) - 1) / (12 * ((p : ℚ)^2 + 1)) * (H.index : ℚ) ≤
      (gonality K (modularQuotient K p N hN ht e H).toScheme.functionField : ℚ) := by
  have hp := (Fact.out : p.Prime).one_lt.le
  have h := theorem_7_5 K p N hN ht e H hH
  have hq : ((p : ℚ) - 1) * (H.index : ℚ) ≤ 12 * ((p : ℚ)^2 + 1) *
      (gonality K (modularQuotient K p N hN ht e H).toScheme.functionField : ℚ) := by
    exact_mod_cast h
  have hd : 0 < (12 : ℚ) * ((p : ℚ)^2 + 1) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  exact hq.trans_eq (mul_comm _ _)

#print axioms theorem_7_5_rational
#print axioms modularQuotientAffineFieldEquiv
#print axioms auxiliaryCurveIso
#print axioms theorem_7_5
end
end IgusaAllTame
