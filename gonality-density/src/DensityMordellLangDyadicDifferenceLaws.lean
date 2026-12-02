import DensityMordellLangDyadicMultiplicationLaws
import DensityMordellLangProjectiveDifferenceLaws
import DensityMordellLangSegreIterateHeight

/-! # Equations of controlled bidegree and height for weighted abelian differences -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
local notation "T" => Additive ((𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ J.toOver)

/-- Equations on a fixed pair of Veronese models computing both [2^r]x+[2^s]y and [2^r]x−[2^s]y.
A finite family suffices at every pair of rational points. Its bidegree is
(2d·4^r,2d·4^s) and its joint logarithmic coefficient height is bounded
by B·(4^r+4^s), uniformly in r,s. -/
theorem exists_heightModel_dyadicSumOrDifferenceLaws (D : AbelianProjectiveHeightData J) :
    ∃ m d : ℕ, 0 < d ∧
      ∃ (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
          MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k) (B : ℝ),
        0 ≤ B ∧ (∀ r s op b t, (Q r s op b t).IsWeightedHomogeneous
          (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) ((2*d)*4^r) ∧ (Q r s op b t).IsWeightedHomogeneous
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) ((2*d)*4^s)) ∧
        (∀ (r s : ℕ) (op : Bool) (x y : T), ∃ (b : D.index × D.index × D.index) (c : k), c ≠ 0 ∧
          (fun t ↦ MvPolynomial.aeval (Sum.elim (projectivePowerCoordinates (m+1) (D.coordinates x))
            (projectivePowerCoordinates (m+1) (D.coordinates y))) (Q r s op b t)) =
            c • projectivePowerCoordinates d (D.coordinates (sumOrDifference op ((2^r : ℕ) • x) ((2^s : ℕ) • y)))) ∧
        ∀ (r s : ℕ) {I : Type u} [Finite I] (op : I → Bool) (b : I → D.index × D.index × D.index)
          (t : I → (Fin d → D.index)) (a : I → ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) →₀ ℕ),
          Height.logHeightAff (fun j ↦ (Q r s (op j) (b j) (t j)).coeff (a j)) ≤ B*((4:ℝ)^r+4^s) := by
  classical
  let := D.finiteIndex
  obtain ⟨m,F,_,_,hF,hDeg,hEval,_⟩ := exists_heightModel_dyadicMultiplicationLaws D
  obtain ⟨d,hd,P,hP,hDiff⟩ := exists_projectiveSumOrDifferenceLaws D
  let Q (r s : ℕ) (op : Bool) (b : D.index × D.index × D.index) (t : Fin d → D.index) :=
    segreFormSubstitution (P op b.2.2 t) (dyadicChartForms F r b.1) (dyadicChartForms F s b.2.1)
  obtain ⟨B,hB,hh⟩ := exists_height_bound_segre_quartic_iterates F hF
    (fun p : Bool × D.index × (Fin d → D.index) ↦ P p.1 p.2.1 p.2.2) (fun p ↦ hP p.1 p.2.1 p.2.2)
  refine ⟨m,d,hd,Q,B,hB,fun r s op b t ↦ segreFormSubstitution_bidegree (hP op b.2.2 t)
    (hDeg r b.1) (hDeg s b.2.1),?_,?_⟩
  · intro r s op x y
    let x' := (2^r : ℕ) • x
    let y' := (2^s : ℕ) • y
    obtain ⟨a,u,hu,hx⟩ := hEval r x
    obtain ⟨b,v,hv,hy⟩ := hEval s y
    obtain ⟨i,c,hc,h⟩ := hDiff op x' y'
    refine ⟨(a,b,i),(u*v)^(2*d)*c,mul_ne_zero (pow_ne_zero _ (mul_ne_zero hu hv)) hc,?_⟩
    funext t
    rw [show Q r s op (a,b,i) t = _ from rfl, aeval_segreFormSubstitution]
    have hxy : (fun p : D.index × D.index ↦
        MvPolynomial.aeval (projectivePowerCoordinates (m+1) (D.coordinates x)) (dyadicChartForms F r a p.1) *
        MvPolynomial.aeval (projectivePowerCoordinates (m+1) (D.coordinates y)) (dyadicChartForms F s b p.2)) =
        (u*v) • segreCoordinates (D.coordinates x') (D.coordinates y') := by
      funext p
      rw [congrFun hx p.1, congrFun hy p.2]
      simp only [Pi.smul_apply, smul_eq_mul, segreCoordinates, x', y']
      ring
    rw [hxy,(hP op i t).aeval_smul,congrFun h t]
    change (u*v)^(2*d)*(c*_) = ((u*v)^(2*d)*c)*_
    exact (mul_assoc _ _ _).symm
  · intro r s I _ op b t a
    exact hh r s (fun j ↦ (op j,(b j).2.2,t j))
      (fun j i ↦ Fin.cons (α := fun _ ↦ D.index) i (fun _ ↦ (b j).1))
      (fun j i ↦ Fin.cons (α := fun _ ↦ D.index) i (fun _ ↦ (b j).2.1)) a

/-- Equations on a fixed pair of Veronese models computing [2^r]x−[2^s]y.
A finite family suffices at every pair of rational points. Its bidegree is
(2d·4^r,2d·4^s) and its joint logarithmic coefficient height is bounded
by B·(4^r+4^s), uniformly in r,s. -/
theorem exists_heightModel_dyadicDifferenceLaws (D : AbelianProjectiveHeightData J) :
    ∃ m d : ℕ, 0 < d ∧
      ∃ (Q : ℕ → ℕ → D.index × D.index × D.index → (Fin d → D.index) →
          MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k) (B : ℝ),
        0 ≤ B ∧ (∀ r s b t, (Q r s b t).IsWeightedHomogeneous
          (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) ((2*d)*4^r) ∧ (Q r s b t).IsWeightedHomogeneous
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) ((2*d)*4^s)) ∧
        (∀ (r s : ℕ) (x y : T), ∃ (b : D.index × D.index × D.index) (c : k), c ≠ 0 ∧
          (fun t ↦ MvPolynomial.aeval (Sum.elim (projectivePowerCoordinates (m+1) (D.coordinates x))
            (projectivePowerCoordinates (m+1) (D.coordinates y))) (Q r s b t)) =
            c • projectivePowerCoordinates d (D.coordinates ((2^r : ℕ) • x - (2^s : ℕ) • y))) ∧
        ∀ (r s : ℕ) {I : Type u} [Finite I] (b : I → D.index × D.index × D.index)
          (t : I → (Fin d → D.index)) (a : I → ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) →₀ ℕ),
          Height.logHeightAff (fun j ↦ (Q r s (b j) (t j)).coeff (a j)) ≤ B*((4:ℝ)^r+4^s) := by
  obtain ⟨m,d,hd,Q,B,hB,hQ,he,hh⟩ := exists_heightModel_dyadicSumOrDifferenceLaws D
  exact ⟨m,d,hd,(fun r s ↦ Q r s false),B,hB,(fun r s ↦ hQ r s false),
    (fun r s ↦ he r s false),(fun r s _ _ ↦ hh r s (fun _ ↦ false))⟩

end GonalityDensity

#print axioms GonalityDensity.exists_heightModel_dyadicDifferenceLaws
