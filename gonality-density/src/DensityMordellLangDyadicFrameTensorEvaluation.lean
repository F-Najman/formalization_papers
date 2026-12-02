import DensityMordellLangDyadicFrameProductValue

open AlgebraicGeometry CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped BigOperators MonObj

namespace GonalityDensity
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}

omit [NumberField k] in
/-- Bihomogeneous coordinate laws absorb independent rescaling on the
two factor charts by one scalar with the stated bidegree. -/
theorem aeval_bihomogeneous_smul {L α β : Type*} [Field L] [Algebra k L]
    (Q : MvPolynomial (α ⊕ β) k) {p q : ℕ}
    (hp : Q.IsWeightedHomogeneous (Sum.elim (fun _ => 1) (fun _ => 0)) p)
    (hq : Q.IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) q)
    (x : α → L) (y : β → L) (a b : L) :
    MvPolynomial.aeval (Sum.elim (a • x) (b • y)) Q =
      (a^p * b^q) * MvPolynomial.aeval (Sum.elim x y) Q := by
  have ha :
      (fun i : α ⊕ β => a ^ Sum.elim (fun _ => 1) (fun _ => 0) i *
        Sum.elim x (b • y) i) = Sum.elim (a • x) (b • y) := by
    funext i
    cases i <;> simp [Pi.smul_apply, smul_eq_mul]
  have hb :
      (fun i : α ⊕ β => b ^ Sum.elim (fun _ => 0) (fun _ => 1) i *
        Sum.elim x y i) = Sum.elim x (b • y) := by
    funext i
    cases i <;> simp [Pi.smul_apply, smul_eq_mul]
  rw [← ha, hp.aeval_pow_mul, ← hb, hq.aeval_pow_mul, mul_assoc]

/-- Exact evaluation contracts for one fixed family of bounded adjacent
dyadic laws. A fixed chart may give zero; at least one chart gives a
nonzero representative at every point. -/
abbrev DyadicFrameTensorEvaluation (D : AbelianProjectiveHeightData J) (m d : ℕ)
    (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
      MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k) : Prop :=
  ∀ {R : Type u} [CommRing R] [Algebra k R]
    {L : Type u} [Field L] [Algebra k L] (φ : R →ₐ[k] L),
    let T := Additive (Over.mk (Spec.algebraMap k L) ⟶ J.toOver)
    ∀ (v : T → D.index → L) (hv : ∀ x, v x ≠ 0),
    (∀ x, (Additive.toMul x).left ≫ D.embedding =
      polynomialProjectivePointOver (k := k) (v x) (hv x)) →
    ∀ {n : ℕ} (a : Fin (n+1) → T) (r : Fin (n+1) → ℕ)
      (V : Fin (n+1) → D.index → R) (scale : Fin (n+1) → L), (∀ i, scale i ≠ 0) →
      (∀ i j, φ (V i j) = scale i * v (a i) j) →
      let evaluate (i : Fin n) (b : D.index × D.index × D.index) (j : D.index) :=
        MvPolynomial.aeval (Sum.elim (fun w : Fin (m+1) → D.index => ∏ l, V i.succ (w l))
          (fun w : Fin (m+1) → D.index => ∏ l, V i.castSucc (w l)))
            (Q (r i.succ) (r i.castSucc) true b (fun _ => j))
      let out (i : Fin n) (j : D.index) :=
        (v ((2^r i.succ : ℕ) • a i.succ + (2^r i.castSucc : ℕ) • a i.castSucc) j)^d
      (∀ i b, ∃ z : L, ∀ j, φ (evaluate i b j) = z * out i j) ∧
      (∃ b : Fin n → D.index × D.index × D.index, ∃ z : Fin n → L,
        (∀ i, z i ≠ 0) ∧ ∀ i j, φ (evaluate i (b i) j) = z i * out i j)

set_option backward.isDefEq.respectTransparency false in
/-- Fixed bounded dyadic laws produce, on the affine factor chart tensor,
a row of polynomials for each adjacent sum. Its image in a field has one
common scalar for the pure powers of the actual adjacent-sum coordinates. -/
theorem exists_dyadicFrameTensorEvaluation (D : AbelianProjectiveHeightData J) :
    ∃ m d : ℕ, 0 < d ∧
      ∃ (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
          MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k) (B : ℝ),
        0 ≤ B ∧
        (∀ r s op b t, (Q r s op b t).IsWeightedHomogeneous
          (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) ((2*d)*4^r) ∧ (Q r s op b t).IsWeightedHomogeneous
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) ((2*d)*4^s)) ∧
        (∀ (r s : ℕ) {I : Type u} [Finite I] (op : I → Bool) (b : I → D.index × D.index × D.index)
          (t : I → (Fin d → D.index)) (a : I → ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) →₀ ℕ),
          Height.logHeightAff (fun j ↦ (Q r s (op j) (b j) (t j)).coeff (a j)) ≤ B*((4:ℝ)^r+4^s)) ∧
        DyadicFrameTensorEvaluation D m d Q := by
  classical
  obtain ⟨m,d,hd,Q,B,hB,hDeg,hEval,hHeight⟩ :=
    exists_heightModel_dyadicSumOrDifferenceLaws_overExtensions D
  refine ⟨m,d,hd,Q,B,hB,hDeg,hHeight,?_⟩
  intro R _ _ L _ _ φ
  dsimp only
  intro v hv hrep n a r V scale hs hV
  have h (i : Fin n) := hEval L v hv hrep (r i.succ) (r i.castSucc) true (a i.succ) (a i.castSucc)
  let c (i : Fin (n+1)) := scale i ^ (m+1)
  let s (i : Fin n) := c i.succ ^ (2*d*4^(r i.succ)) * c i.castSucc ^ (2*d*4^(r i.castSucc))
  have hc (i : Fin (n+1)) : c i ≠ 0 := pow_ne_zero _ (hs i)
  have he (i : Fin n) : s i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hc i.succ)) (pow_ne_zero _ (hc i.castSucc))
  have hPower (i : Fin (n+1)) (j : Fin (m+1) → D.index) :
      φ (∏ l, V i (j l)) =
        (c i • projectivePowerCoordinates (m+1) (v (a i))) j := by
    simp [projectivePowerCoordinates, map_prod, hV, Finset.prod_mul_distrib, c]
  have hMap (i : Fin n) (p : MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k) :
      φ (MvPolynomial.aeval (Sum.elim ((fun w : Fin (m+1) → D.index => ∏ l, V i.succ (w l)))
        ((fun w : Fin (m+1) → D.index => ∏ l, V i.castSucc (w l)))) p) =
      MvPolynomial.aeval (Sum.elim ((c i.succ • projectivePowerCoordinates (m+1) (v (a i.succ))))
        (c i.castSucc • projectivePowerCoordinates (m+1) (v (a i.castSucc)))) p := by
    rw [← AlgHom.comp_apply]
    congr 1
    ext x
    cases x <;> simp [hPower]
  have hExact (i : Fin n) (b : D.index × D.index × D.index) (z : L)
      (hz : (fun t => MvPolynomial.aeval
        (Sum.elim (projectivePowerCoordinates (m+1) (v (a i.succ)))
          (projectivePowerCoordinates (m+1) (v (a i.castSucc))))
        (Q (r i.succ) (r i.castSucc) true b t)) =
        z • projectivePowerCoordinates d (v (sumOrDifference true
          ((2^r i.succ : ℕ) • a i.succ) ((2^r i.castSucc : ℕ) • a i.castSucc)))) (j : D.index) :
      φ (MvPolynomial.aeval (Sum.elim (fun w : Fin (m+1) → D.index => ∏ l, V i.succ (w l))
        (fun w : Fin (m+1) → D.index => ∏ l, V i.castSucc (w l)))
          (Q (r i.succ) (r i.castSucc) true b (fun _ => j))) =
        (s i * z) * (v ((2^r i.succ : ℕ) • a i.succ + (2^r i.castSucc : ℕ) • a i.castSucc) j)^d := by
    rw [hMap, aeval_bihomogeneous_smul _ (hDeg _ _ _ _ _).1 (hDeg _ _ _ _ _).2]
    have ht := congrFun hz (fun _ => j)
    simp [sumOrDifference, projectivePowerCoordinates, Pi.smul_apply, smul_eq_mul] at ht
    rw [ht]
    exact (mul_assoc _ _ _).symm
  refine ⟨?_, ?_⟩
  · intro i b
    obtain ⟨z, hz⟩ := (h i).1 b
    exact ⟨s i * z, hExact i b z hz⟩
  · have hh (i : Fin n) := (h i).2
    choose b z hz hv' using hh
    exact ⟨b,fun i => s i * z i,fun i => mul_ne_zero (he i) (hz i),
      fun i => hExact i (b i) (z i) (hv' i)⟩

end GonalityDensity

#print axioms GonalityDensity.exists_dyadicFrameTensorEvaluation

#print axioms GonalityDensity.aeval_bihomogeneous_smul
