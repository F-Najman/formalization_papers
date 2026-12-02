import DensityMordellLangDyadicFrameTensorEvaluation

namespace GonalityDensity

open MvPolynomial CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped BigOperators MonObj

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}

omit [NumberField k] in
/-- Specializing a nonzero polynomial frame coordinate on the affine
chart detects its nonvanishing in the tensor of factor fields. -/
theorem aeval_ne_zero_of_specialization
    {S R L σ : Type u} [CommRing S] [CommRing R] [CommRing L]
    [Algebra k S] [Algebra k R] [Algebra k L] (ρ : S →ₐ[k] R) (hρ : Function.Injective ρ)
    (χ : S →ₐ[k] L) (y : σ → S) (P : MvPolynomial σ k)
    (h : aeval (fun i => χ (y i)) P ≠ 0) : aeval (fun i => ρ (y i)) P ≠ 0 := by
  have hEval {T : Type u} [CommRing T] [Algebra k T] (f : S →ₐ[k] T) :
      aeval (fun i => f (y i)) P = f (aeval y P) := by
    rw [← AlgHom.comp_apply]
    congr 1
    ext i
    simp
  intro h0
  apply h
  have he : aeval y P = 0 := hρ ((hEval ρ).symm.trans (h0.trans (map_zero ρ).symm))
  exact (hEval χ).trans ((congrArg χ he).trans (map_zero χ))

set_option backward.isDefEq.respectTransparency false in
/-- Fixed chart choices can be selected using the prescribed extension
point of an affine chart and used in any faithful receiver of that chart.
Every selected adjacent law has a nonzero pure coordinate in both rings. -/
theorem exists_dyadicFrameNonzeroSpecialization (D : AbelianProjectiveHeightData J) (m d : ℕ)
    (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
      MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k)
    (hLaw : DyadicFrameTensorEvaluation D m d Q) :
        ∀ {S R : Type u} [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
          {L : Type u} [Field L] [Algebra k L] (ρ : S →ₐ[k] R) (_ : Function.Injective ρ)
          (χ : S →ₐ[k] L),
          let T := Additive (Over.mk (Spec.algebraMap k L) ⟶ J.toOver)
          ∀ (v : T → D.index → L) (hv : ∀ x, v x ≠ 0),
          (∀ x, (Additive.toMul x).left ≫ D.embedding =
            polynomialProjectivePointOver (k := k) (v x) (hv x)) →
          ∀ {n : ℕ} (a : Fin (n+1) → T) (r : Fin (n+1) → ℕ)
            (V : Fin (n+1) → D.index → S) (scale : Fin (n+1) → L), (∀ i, scale i ≠ 0) →
            (∀ i j, χ (V i j) = scale i * v (a i) j) →
            let Z (i : Fin n) : ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) → S :=
              Sum.elim (fun w : Fin (m+1) → D.index => ∏ l, V i.succ (w l))
                (fun w : Fin (m+1) → D.index => ∏ l, V i.castSucc (w l))
            ∃ b : Fin n → D.index × D.index × D.index,
              ∀ i, ∃ j : D.index,
                aeval (fun l => χ (Z i l)) (Q (r i.succ) (r i.castSucc) true (b i) (fun _ => j)) ≠ 0 ∧
                aeval (fun l => ρ (Z i l)) (Q (r i.succ) (r i.castSucc) true (b i) (fun _ => j)) ≠ 0 := by
  classical
  intro S R _ _ _ _ L _ _ ρ hρ χ
  dsimp only
  intro v hv hrep n a r V scale hs hV
  obtain ⟨b,z,hz,hEval⟩ := (hLaw χ v hv hrep a r V scale hs hV).2
  refine ⟨b,?_⟩
  intro i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp
    (hv ((2^r i.succ : ℕ) • a i.succ + (2^r i.castSucc : ℕ) • a i.castSucc))
  let Z := Sum.elim (fun w : Fin (m+1) → D.index => ∏ l, V i.succ (w l))
    (fun w : Fin (m+1) → D.index => ∏ l, V i.castSucc (w l))
  let P := Q (r i.succ) (r i.castSucc) true (b i) (fun _ => j)
  have he : aeval (fun l => χ (Z l)) P = χ (aeval Z P) := by
    rw [← AlgHom.comp_apply]
    congr 1
    ext l
    simp
  have hn : aeval (fun l => χ (Z l)) P ≠ 0 := by
    rw [he, hEval i j]
    exact mul_ne_zero (hz i) (pow_ne_zero _ hj)
  exact ⟨j, hn, aeval_ne_zero_of_specialization ρ hρ χ Z P hn⟩

end GonalityDensity

#print axioms GonalityDensity.exists_dyadicFrameNonzeroSpecialization
