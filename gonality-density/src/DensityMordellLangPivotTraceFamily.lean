import DensityMordellLangPolynomialMatrixTemplate
import DensityMordellLangScaledPolynomialMatrixEval

namespace GonalityDensity

open Matrix MvPolynomial Finset

abbrev PivotTraceInput (ι κ σ : Type*) (d : ℕ) :=
  Unit ⊕ ((ι ⊕ κ) × ι) ⊕ (Option σ × (ι ⊕ κ) × (ι ⊕ κ)) ⊕ Fin (d+1)

noncomputable def pivotTraceDenominator {R ι κ σ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {d : ℕ} (g : PivotTraceInput ι κ σ d → R) : R :=
  (Matrix.of (fun i j : ι ↦ g (.inr (.inl (.inl i,j))))).det * g (.inl ())

noncomputable def pivotTraceGenerator {R ι κ σ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} (g : PivotTraceInput ι κ σ d → R) (l : Option σ) : Matrix κ κ R :=
  pivotMultiplicationMatrix
    (Matrix.of fun i j ↦ g (.inr (.inl (i,j))))
    (Matrix.of fun i j ↦ g (.inr (.inr (.inl (l,i,j)))))

/-- The selected trace matrices comprise a multiplier, the generators for
the variable degree words, and the fixed words used for the trace pairing. -/
noncomputable def pivotTraceMatrices {R ι κ σ B : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} (v : B → List σ) (g : PivotTraceInput ι κ σ d → R) :
    Unit ⊕ σ ⊕ B → Matrix κ κ R :=
  Sum.elim (fun _ ↦ ∑ l : Fin (d+1),
    (g (.inr (.inr (.inr l))) * pivotTraceDenominator g ^ (d-l.val)) •
      (pivotTraceGenerator g none)^l.val)
    (Sum.elim (fun l ↦ pivotTraceGenerator g (some l))
      (fun i ↦ ((v i).map (fun l ↦ pivotTraceGenerator g (some l))).prod))

theorem pivotTraceMatrices_map {R S ι κ σ B : Type*} [CommRing R] [CommRing S]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} (f : R →+* S) (v : B → List σ) (g : PivotTraceInput ι κ σ d → R)
    (l : Unit ⊕ σ ⊕ B) :
    f.mapMatrix (pivotTraceMatrices v g l) = pivotTraceMatrices v (f ∘ g) l := by
  classical
  have hD : f (pivotTraceDenominator g) = pivotTraceDenominator (f ∘ g) := by
    rw [pivotTraceDenominator, map_mul, f.map_det]
    rfl
  have hM (l : Option σ) : f.mapMatrix (pivotTraceGenerator g l) =
      pivotTraceGenerator (f ∘ g) l := by
    change (pivotTraceGenerator g l).map f = _
    rw [pivotTraceGenerator, pivotMultiplicationMatrix_map]
    rfl
  have hpow (l : Option σ) (n : ℕ) : f.mapMatrix ((pivotTraceGenerator g l)^n) =
      (pivotTraceGenerator (f ∘ g) l)^n := by
    rw [show f.mapMatrix ((pivotTraceGenerator g l)^n) = (f.mapMatrix (pivotTraceGenerator g l))^n from
      (f.mapMatrix : Matrix κ κ R →+* Matrix κ κ S).map_pow _ _, hM]
  cases l with
  | inl l =>
    change f.mapMatrix (∑ l : Fin (d+1), _ ) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hsmul (a : R) (M : Matrix κ κ R) :
        f.mapMatrix (a • M) = f a • f.mapMatrix M := by
      ext i j : 1
      exact map_mul f a (M i j)
    change f.mapMatrix ((g (.inr (.inr (.inr l))) * pivotTraceDenominator g ^ (d-l.val)) •
      (pivotTraceGenerator g none)^l.val) = _
    rw [hsmul,map_mul f,map_pow f,hD,hpow]
    rfl
  | inr l =>
    cases l with
    | inl l => exact hM (some l)
    | inr i =>
      change f.mapMatrix (List.map (fun x ↦ pivotTraceGenerator g (some x)) (v i)).prod =
        (List.map (fun x ↦ pivotTraceGenerator (f ∘ g) (some x)) (v i)).prod
      generalize v i = W
      induction W with
      | nil => exact map_one (f.mapMatrix : Matrix κ κ R →+* Matrix κ κ S)
      | cons j W ih => rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,map_mul,hM,ih]

/-- Joint coefficient bounds in the fixed denominator-free trace formulas. -/
theorem exists_uniform_pivotTraceMatrices_bounds {k τ ι κ σ B : Type*}
    [Field k] [NumberField k] [Finite τ]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [Fintype B]
    (D d : ℕ) (v : B → List σ) :
    ∃ (E : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (g : PivotTraceInput ι κ σ d → MvPolynomial τ k),
        (∀ l, (g l).totalDegree ≤ D) →
        (∀ l i j, (pivotTraceMatrices v g l i j).totalDegree ≤ E) ∧
        ∀ {U : Type*} [Finite U] (q : U → (Unit ⊕ σ ⊕ B) × κ × κ) (a : U → τ →₀ ℕ),
          Height.logHeightAff (fun u ↦ (pivotTraceMatrices v g (q u).1 (q u).2.1 (q u).2.2).coeff (a u)) ≤
            C₀ + C₁ * Height.logHeightAff
              (fun b : PivotTraceInput ι κ σ d × criticalLowMonomials τ D ↦ (g b.1).coeff b.2.val) := by
  classical
  let F (R : Type _) [CommRing R] (g : PivotTraceInput ι κ σ d → MvPolynomial τ R)
      (l : (Unit ⊕ σ ⊕ B) × κ × κ) := pivotTraceMatrices v g l.1 l.2.1 l.2.2
  obtain ⟨E,C₀,C₁,h₀,h₁,h⟩ :=
    exists_uniform_height_of_natural_polynomial_family (k := k) D F
      (fun f g o ↦ congrFun (congrFun (pivotTraceMatrices_map (MvPolynomial.map f) v g o.1) o.2.1) o.2.2)
  exact ⟨E,C₀,C₁,h₀,h₁, fun g hg ↦ ⟨fun l i j ↦ (h g hg).1 (l,i,j),(h g hg).2⟩⟩

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_pivotTraceMatrices_bounds
