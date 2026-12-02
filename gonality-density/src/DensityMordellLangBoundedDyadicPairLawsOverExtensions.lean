import DensityMordellLangDyadicDifferenceLaws
import DensityMordellLangBoundedDyadicLawsOverExtensions
import DensityMordellLangAbelianSegrePointOver

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}

omit [NumberField k] in
private theorem aeval_segreFormSubstitution_overExtension {L α β σ τ : Type*}
    [Field L] [Algebra k L] (P : MvPolynomial (α × β) k)
    (F : α → MvPolynomial σ k) (G : β → MvPolynomial τ k) (x : σ → L) (y : τ → L) :
    aeval (Sum.elim x y) (segreFormSubstitution P F G) =
      aeval (fun p : α × β ↦ aeval x (F p.1) * aeval y (G p.2)) P := by
  unfold segreFormSubstitution
  rw [← AlgHom.comp_apply]
  congr 1
  ext p
  simp [aeval_rename, Function.comp_def]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Equations on a fixed pair of Veronese models computing both [2^r]x+[2^s]y and [2^r]x−[2^s]y.
A finite family suffices at every pair of rational points. Its bidegree is
(2d·4^r,2d·4^s) and its joint logarithmic coefficient height is bounded
by B·(4^r+4^s), uniformly in r,s. -/
theorem exists_heightModel_dyadicSumOrDifferenceLaws_overExtensions (D : AbelianProjectiveHeightData J) :
    ∃ m d : ℕ, 0 < d ∧
      ∃ (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
          MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k) (B : ℝ),
        0 ≤ B ∧ (∀ r s op b t, (Q r s op b t).IsWeightedHomogeneous
          (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) ((2*d)*4^r) ∧ (Q r s op b t).IsWeightedHomogeneous
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) ((2*d)*4^s)) ∧
        (∀ (L : Type u) [Field L] [Algebra k L],
          let T := Additive (Over.mk (Spec.algebraMap k L) ⟶ J.toOver)
          ∀ (v : T → D.index → L) (hv : ∀ x, v x ≠ 0),
          (∀ x, (Additive.toMul x).left ≫ D.embedding =
            polynomialProjectivePointOver (k := k) (v x) (hv x)) →
          ∀ (r s : ℕ) (op : Bool) (x y : T),
            let eval (b : D.index × D.index × D.index) :=
              fun t ↦ MvPolynomial.aeval (Sum.elim (projectivePowerCoordinates (m+1) (v x))
                (projectivePowerCoordinates (m+1) (v y))) (Q r s op b t)
            let out := projectivePowerCoordinates d (v (sumOrDifference op ((2^r : ℕ) • x) ((2^s : ℕ) • y)))
            (∀ b, ∃ c : L, eval b = c • out) ∧
            (∃ (b : D.index × D.index × D.index) (c : L), c ≠ 0 ∧ eval b = c • out)) ∧
        ∀ (r s : ℕ) {I : Type u} [Finite I] (op : I → Bool) (b : I → D.index × D.index × D.index)
          (t : I → (Fin d → D.index)) (a : I → ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) →₀ ℕ),
          Height.logHeightAff (fun j ↦ (Q r s (op j) (b j) (t j)).coeff (a j)) ≤ B*((4:ℝ)^r+4^s) := by
  classical
  let := D.finiteIndex
  obtain ⟨m,F,_,_,hF,hDeg,hEval,_⟩ := exists_heightModel_dyadicMultiplicationLaws_overExtensions D
  obtain ⟨d,hd,P,hP,hDiff⟩ := exists_projectiveSumOrDifferenceLaws_at_pairProjections D
  let Q (r s : ℕ) (op : Bool) (b : D.index × D.index × D.index) (t : Fin d → D.index) :=
    segreFormSubstitution (P op b.2.2 t) (dyadicChartForms F r b.1) (dyadicChartForms F s b.2.1)
  obtain ⟨B,hB,hh⟩ := exists_height_bound_segre_quartic_iterates F hF
    (fun p : Bool × D.index × (Fin d → D.index) ↦ P p.1 p.2.1 p.2.2) (fun p ↦ hP p.1 p.2.1 p.2.2)
  refine ⟨m,d,hd,Q,B,hB,fun r s op b t ↦ segreFormSubstitution_bidegree (hP op b.2.2 t)
    (hDeg r b.1) (hDeg s b.2.1),?_,?_⟩
  · intro L _ _
    dsimp only
    intro v hv hrep r s op x y
    let x' := (2^r : ℕ) • x
    let y' := (2^s : ℕ) • y
    let q := lift x'.toMul y'.toMul
    have hPair : q ≫ abelianSumDifference J = lift (x' + y').toMul (x' - y').toMul := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [q,abelianSumDifference, MonObj.comp_mul]
      · simp [q, abelianSumDifference, MonObj.comp_mul, GrpObj.comp_inv, div_eq_mul_inv]
    have h₀ : q.left ≫ (fst J.toOver J.toOver).left ≫ D.embedding =
        polynomialProjectivePointOver (k := k) (v x') (hv x') := by
      rw [← Category.assoc, ← Over.comp_left, lift_fst]
      exact hrep _
    have h₁ : q.left ≫ (snd J.toOver J.toOver).left ≫ D.embedding =
        polynomialProjectivePointOver (k := k) (v y') (hv y') := by
      rw [← Category.assoc, ← Over.comp_left, lift_snd]
      exact hrep _
    have hp₀ : (q.left ≫ (abelianSumDifference J).left) ≫
        (fst J.toOver J.toOver).left ≫ D.embedding =
        polynomialProjectivePointOver (k := k) (v (x'+y')) (hv _) := by
      rw [← Over.comp_left, hPair, ← Category.assoc, ← Over.comp_left, lift_fst]
      exact hrep _
    have hp₁ : (q.left ≫ (abelianSumDifference J).left) ≫
        (snd J.toOver J.toOver).left ≫ D.embedding =
        polynomialProjectivePointOver (k := k) (v (x'-y')) (hv _) := by
      rw [← Over.comp_left, hPair, ← Category.assoc, ← Over.comp_left, lift_snd]
      exact hrep _
    have hMain (a b i : D.index) : ∃ c : L,
        (c ≠ 0 ↔ (v x' a)^m ≠ 0 ∧ (v y' b)^m ≠ 0 ∧
          (if op then v (x'-y') i else v (x'+y') i) ≠ 0) ∧
        (fun t => MvPolynomial.aeval (Sum.elim (projectivePowerCoordinates (m+1) (v x))
          (projectivePowerCoordinates (m+1) (v y))) (Q r s op (a,b,i) t)) =
        c • projectivePowerCoordinates d (v (sumOrDifference op x' y')) := by
      obtain ⟨u,hu,hx⟩ := hEval L v hv hrep r x a
      obtain ⟨w,hw,hy⟩ := hEval L v hv hrep s y b
      obtain ⟨c,hc,h⟩ := hDiff L q.left (v x') (v y') (v (x'+y')) (v (x'-y'))
        (hv _) (hv _) (hv _) (hv _) h₀ h₁ hp₀ hp₁ op i
      refine ⟨(u*w)^(2*d)*c, ?_, ?_⟩
      · simp [x', y', hd.ne', hu, hw, hc, and_assoc]
      · funext t
        rw [show Q r s op (a,b,i) t = _ from rfl, aeval_segreFormSubstitution_overExtension]
        have hxy : (fun p : D.index × D.index ↦
            MvPolynomial.aeval (projectivePowerCoordinates (m+1) (v x)) (dyadicChartForms F r a p.1) *
            MvPolynomial.aeval (projectivePowerCoordinates (m+1) (v y)) (dyadicChartForms F s b p.2)) =
            (u*w) • segreCoordinates (v x') (v y') := by
          funext p
          rw [congrFun hx p.1, congrFun hy p.2]
          simp only [Pi.smul_apply, smul_eq_mul, segreCoordinates, x', y']
          ring
        rw [hxy,(hP op i t).aeval_smul_of_algebra,congrFun h t]
        have hOut : (if op then v (x'+y') else v (x'-y')) = v (sumOrDifference op x' y') := by
          cases op <;> rfl
        rw [hOut]
        change (u*w)^(2*d)*(c*_) = ((u*w)^(2*d)*c)*_
        exact (mul_assoc _ _ _).symm
    refine ⟨fun b => ?_, ?_⟩
    · obtain ⟨c,_,hc⟩ := hMain b.1 b.2.1 b.2.2
      exact ⟨c,hc⟩
    · obtain ⟨a,ha⟩ := Function.ne_iff.mp (hv x')
      obtain ⟨b,hb⟩ := Function.ne_iff.mp (hv y')
      have hn : (if op then v (x'-y') else v (x'+y')) ≠ 0 := by split <;> apply hv
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      have hi' : (if op then v (x'-y') i else v (x'+y') i) ≠ 0 := by
        cases op <;> simpa using hi
      obtain ⟨c,hc,he⟩ := hMain a b i
      exact ⟨(a,b,i),c,hc.mpr ⟨pow_ne_zero _ ha,pow_ne_zero _ hb,hi'⟩,he⟩
  · intro r s I _ op b t a
    exact hh r s (fun j ↦ (op j,(b j).2.2,t j))
      (fun j i ↦ Fin.cons (α := fun _ ↦ D.index) i (fun _ ↦ (b j).1))
      (fun j i ↦ Fin.cons (α := fun _ ↦ D.index) i (fun _ ↦ (b j).2.1)) a

end GonalityDensity

#print axioms GonalityDensity.exists_heightModel_dyadicSumOrDifferenceLaws_overExtensions
