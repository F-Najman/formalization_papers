import DensityMordellLangFiniteDominantProjectiveChart
import DensityMordellLangProjectionDenominatorChart
import TauCeti.NumberTheory.Height.Basic

/-! # Actual equations and generators in the selected projective chart -/

namespace GonalityDensity

open MvPolynomial HomogeneousLocalization

universe u

variable {k R σ : Type u} [Field k] [CommRing R] [Algebra k R]
  {n : ℕ} (H : ℕ → Submodule k R) [GradedAlgebra H]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The selected projective chart’s complementary coordinates are the actual
images of the non-projection homogeneous generators divided by the unit row. -/
noncomputable def projectionChartComplementaryCoordinates
    (g : homogeneousSubmodule (Fin (n+1)) k →+*ᵍ H)
    (p : homogeneousSubmodule (Option (σ ⊕ Fin n)) k →+*ᵍ H) (i : Fin (n+1)) :
    σ → projectionSourceChart g i 1 :=
  fun j => projectionChartReadCone g i 1 (p (X (some (Sum.inl j))))

/-- On the actual chart of the selected cone, complementary coordinates
generate over the polynomial projection ring. Equations of any containing
cone give their actual denominator-one affine equations. -/
theorem projectionChart_generation_and_specialized_cuts
    (g : homogeneousSubmodule (Fin (n+1)) k →+*ᵍ H)
    (p : homogeneousSubmodule (Option (σ ⊕ Fin n)) k →+*ᵍ H)
    (i : Fin (n+1)) (hp : Function.Surjective p)
    (hpC : ∀ a : k, p (C a) = g (C a))
    (hzero : p (X none) = g (X i))
    (hsucc : ∀ j : Fin n, p (X (some (Sum.inr j))) = g (X (i.succAbove j))) :
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    let y := projectionChartComplementaryCoordinates H g p i
    Algebra.adjoin (MvPolynomial (Fin n) k) (Set.range y) = ⊤ ∧
      ∀ F : MvPolynomial (Option (σ ⊕ Fin n)) k,
      MvPolynomial.aeval (Sum.elim y (fun j => algebraMap (MvPolynomial (Fin n) k) A (X j)))
        (projectionDenominatorSpecialization 1 F) = projectionChartReadCone g i 1 (p F) := by
  intro A ρ y
  letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
  letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  let q := projectionChartReadCone g i 1
  let z (v : Option (σ ⊕ Fin n)) : A := q (p (X v))
  have hz0 : z none = 1 := by
    change q (p (X none)) = 1
    rw [hzero]
    exact (by simpa only [normalizedProjectionDenominator, inv_one, map_one, one_mul] using
      projectionChartReadCone_denominator g i 1)
  have hzX (j : Fin n) : z (some (Sum.inr j)) = ρ (X j) := by
    change q (p (X (some (Sum.inr j)))) = ρ (X j)
    rw [hsucc]
    exact (projectionChartCoordinateHom_X_eq_readCone g i 1 one_ne_zero j).symm
  have hzC (a : k) : q (p (C a)) = ρ (C a) := by
    rw [hpC]
    exact (projectionChartCoordinateHom_C_eq_readCone g i 1 one_ne_zero a).symm
  have he : (MvPolynomial.aeval (R := k) z).toRingHom = q.comp p.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.aeval (R := k) z (C a) = q (p (C a))
      rw [MvPolynomial.aeval_C, hzC]
      rfl
    · intro v
      exact MvPolynomial.aeval_X _ _
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := k) z) := by
    change Function.Surjective ⇑((MvPolynomial.aeval (R := k) z).toRingHom)
    rw [he]
    exact (projectionChartReadCone_surjective g i 1).comp hp
  let U := Algebra.adjoin (MvPolynomial (Fin n) k) (Set.range y)
  have hzU (v : Option (σ ⊕ Fin n)) : z v ∈ U := by
    cases v with
    | none => rw [hz0]; exact U.one_mem
    | some v =>
      cases v with
      | inl i => exact Algebra.subset_adjoin (Set.mem_range_self i)
      | inr j => rw [hzX]; exact U.algebraMap_mem (X j)
  constructor
  · apply top_unique
    intro a ha
    clear ha
    obtain ⟨f, rfl⟩ := hsurj a
    induction f using MvPolynomial.induction_on with
    | C b =>
        rw [MvPolynomial.aeval_C]
        exact U.algebraMap_mem (C b)
    | add f₁ f₂ h₁ h₂ =>
        rw [map_add]
        exact U.add_mem h₁ h₂
    | mul_X f j hf =>
        simpa only [map_mul, MvPolynomial.aeval_X] using U.mul_mem hf (hzU j)
  · intro F
    rw [projectionDenominatorSpecialization_eq_aeval, map_one]
    have hcomp : (MvPolynomial.aeval (R := k) (Sum.elim y (fun j => ρ (X j)))).comp
        (MvPolynomial.aeval (fun v : Option (σ ⊕ Fin n) =>
          v.elim (1 : MvPolynomial (σ ⊕ Fin n) k) X)) =
        MvPolynomial.aeval z := by
      apply MvPolynomial.algHom_ext
      intro v
      cases v with
      | none => simp [hz0]
      | some v =>
        cases v with
        | inl i => simp [projectionChartComplementaryCoordinates, z, y, q]
        | inr j => simp [hzX]
    change ((MvPolynomial.aeval (R := k) (Sum.elim y (fun j => ρ (X j)))).comp
      (MvPolynomial.aeval (fun v : Option (σ ⊕ Fin n) =>
        v.elim (1 : MvPolynomial (σ ⊕ Fin n) k) X))) F = q (p F)
    rw [hcomp]
    change (MvPolynomial.aeval (R := k) z).toRingHom F = q (p F)
    rw [he]
    rfl

/-- The selected rational chart center is the tuple of actual coordinate
ratios in the reordered homogeneous coordinates. -/
theorem projectionChart_point_coordinates
    (g : homogeneousSubmodule (Fin (n+1)) k →+*ᵍ H)
    (p : homogeneousSubmodule (Option (σ ⊕ Fin n)) k →+*ᵍ H)
    (i : Fin (n+1))
    (hzero : p (X none) = g (X i))
    (hsucc : ∀ j : Fin n, p (X (some (Sum.inr j))) = g (X (i.succAbove j)))
    (eval : R →+* k) (hconst : ∀ a : k, eval (g (C a)) = a)
    (hu : IsUnit (eval (g (normalizedProjectionDenominator i 1)))) :
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    let y := projectionChartComplementaryCoordinates H g p i
    let φ := projectionChartPointAlgHom g i 1 one_ne_zero eval hconst hu
    ∀ j : σ ⊕ Fin n, j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k)) =
      eval (p (X (some j))) / eval (p (X none)) := by
  intro A ρ y φ j
  have hd : eval (g (normalizedProjectionDenominator i 1)) = eval (p (X none)) := by
    rw [hzero]
    simp [normalizedProjectionDenominator]
  cases j with
  | inl j =>
    change Away.lift H eval hu (projectionChartReadCone g i 1 (p (X (some (.inl j))))) = _
    exact (projectionChartReadCone_eval_degree_one g i 1 eval hu
       (p (X (some (.inl j)))) (p.map_mem (isHomogeneous_X _ _))).trans (by rw [hd])
  | inr j =>
    change Away.lift H eval hu (projectionChartCoordinateHom g i 1 one_ne_zero (X j)) = _
    rw [projectionChartCoordinateHom_eval_X, hd, hsucc]

/-- The affine height of the actual chart center is bounded by the projective
height of the reordered homogeneous coordinates at the same rational point. -/
theorem projectionChart_center_height_le
    [NumberField k] [Fintype σ]
    (g : homogeneousSubmodule (Fin (n+1)) k →+*ᵍ H)
    (p : homogeneousSubmodule (Option (σ ⊕ Fin n)) k →+*ᵍ H)
    (i : Fin (n+1))
    (hzero : p (X none) = g (X i))
    (hsucc : ∀ j : Fin n, p (X (some (Sum.inr j))) = g (X (i.succAbove j)))
    (eval : R →+* k) (hconst : ∀ a : k, eval (g (C a)) = a)
    (hu : IsUnit (eval (g (normalizedProjectionDenominator i 1)))) :
    let A := projectionSourceChart g i 1
    let ρ := projectionChartCoordinateHom g i 1 one_ne_zero
    letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
    letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
    let y := projectionChartComplementaryCoordinates H g p i
    let φ := projectionChartPointAlgHom g i 1 one_ne_zero eval hconst hu
    Height.logHeightAff (fun j : σ ⊕ Fin n => j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k))) ≤
      (Fintype.card (σ ⊕ Fin n) : ℝ) *
        Height.logHeight (fun v : Option (σ ⊕ Fin n) => eval (p (X v))) := by
  intro A ρ y φ
  letI : Algebra (MvPolynomial (Fin n) k) A := ρ.toAlgebra
  letI : Algebra k A := (ρ.comp MvPolynomial.C).toAlgebra
  rw [show (fun j : σ ⊕ Fin n => j.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k))) =
    (fun j : σ ⊕ Fin n => eval (p (X (some j))) / eval (p (X none))) from
      funext (projectionChart_point_coordinates H g p i hzero hsucc eval hconst hu)]
  refine (Height.logHeightAff_le_sum_logHeight₁ _).trans ?_
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (σ ⊕ Fin n))) (fun j _ =>
    Height.logHeight₁_div_le_logHeight (fun v : Option (σ ⊕ Fin n) => eval (p (X v))) (some j) none)
  simpa [nsmul_eq_mul] using h

#print axioms projectionChart_generation_and_specialized_cuts
#print axioms projectionChart_center_height_le

end GonalityDensity
