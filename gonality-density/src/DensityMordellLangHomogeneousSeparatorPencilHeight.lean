import DensityMordellLangHomogeneousSeparatorPencil
import DensityMordellLangPolynomialMatrixTemplate

namespace GonalityDensity

open MvPolynomial Finset

/-- Uniform arithmetic control on the complete coefficient array of a homogeneous
separator pencil, using its inhomogeneous input, homogenizing form and scalar pencil. -/
theorem exists_uniform_height_of_separator_pencil
    {k σ : Type*} [Field k] [NumberField k] [Finite σ] (D : ℕ) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (T L : MvPolynomial σ k) (c : Fin (D+1) → k),
        T.totalDegree ≤ D → L.totalDegree ≤ 1 →
        (∑ i : Fin (D+1), c i • (L^(D-i.val) * homogeneousComponent i.val T)).logHeight ≤
          C₀ + C₁ * Height.logHeightAff
            (fun b : (Unit ⊕ Unit ⊕ Fin (D+1)) × criticalLowMonomials σ (D+1) ↦
              (b.1.elim (fun _ ↦ T) (Sum.elim (fun _ ↦ L) (fun i ↦ C (c i)))).coeff b.2.val) := by
  classical
  let I := Unit ⊕ Unit ⊕ Fin (D+1)
  let F (R : Type _) [CommRing R] (g : I → MvPolynomial σ R) (_ : Unit) :=
    ∑ i : Fin (D+1), g (.inr (.inr i)) *
      (g (.inr (.inl ()))^(D-i.val) * homogeneousComponent i.val (g (.inl ())))
  have hF {R S : Type _} [CommRing R] [CommRing S] (f : R →+* S)
      (g : I → MvPolynomial σ R) (o : Unit) :
      map f (F R g o) = F S (fun i ↦ map f (g i)) o := by
    have H (j : ℕ) (p : MvPolynomial σ R) :
        map f (homogeneousComponent j p) = homogeneousComponent j (map f p) := by
      ext a
      simp only [coeff_map, coeff_homogeneousComponent]
      split <;> simp
    simp [F, map_sum, map_mul, map_pow, H]
  obtain ⟨_,C₀,C₁,h₀,h₁,h⟩ :=
    exists_uniform_height_of_natural_polynomial_family (k := k) (D+1) F (@hF)
  refine ⟨C₀,C₁,h₀,h₁,?_⟩
  intro T L c hT hL
  let g : I → MvPolynomial σ k := Sum.elim (fun _ ↦ T) (Sum.elim (fun _ ↦ L) (fun i ↦ C (c i)))
  have hg (i : I) : (g i).totalDegree ≤ D+1 := by
    rcases i with _|i
    · exact hT.trans (Nat.le_succ _)
    · rcases i with _|i
      · exact hL.trans (by omega)
      · exact (totalDegree_C _).le.trans (Nat.zero_le _)
  let S := F k g ()
  have hS : S = ∑ i : Fin (D+1), c i • (L^(D-i.val) * homogeneousComponent i.val T) := by
    simp [S,F,g,smul_eq_C_mul]
  rw [← hS, MvPolynomial.logHeight_eq_coeff S S.support (fun _ h ↦ h)]
  exact (Height.logHeight_le_logHeightAff _).trans ((h g hg).2
    (fun _ : S.support ↦ ()) (fun u ↦ u.val))

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_height_of_separator_pencil
