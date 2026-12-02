import DensityMordellLangPureComponentCut
import DensityMordellLangUniversalCenterLayer
import DensityMordellLangUniversalProjectionRelationHeight
import DensityMordellLangSelectedTraceNormalization

/-! # Arithmetic cost of preserving the selected component during a cut -/

namespace GonalityDensity

open MvPolynomial Finset Height

/-- At fixed degrees the pencil of normalized powers has height bounded
linearly in the projective heights of the two input forms. The constant
is uniform in all coefficients and in the bounded pencil parameter. -/
theorem exists_uniform_normalized_pencil_height {k σ : Type*} [Field k] [NumberField k]
    [Fintype σ] (d e N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Q P : MvPolynomial σ k,
      Q.IsHomogeneous d → P.IsHomogeneous e → Q ≠ 0 → P ≠ 0 →
      ∃ u v : k, u ≠ 0 ∧ v ≠ 0 ∧ ∀ c : ℕ, c ≤ N →
        ((C u * Q)^e + C (c : k)*(C v * P)^d).logHeight ≤
          B * (1 + Q.logHeight + P.logHeight) := by
  classical
  let deg : Bool → ℕ := fun i ↦ if i then e else d
  let T := CenterCoeffIndex σ deg
  let : Fintype T := Fintype.ofFinite _
  let f (i : Bool) : MvPolynomial σ (MvPolynomial T k) := universalCenterCut deg i
  let Z (c : Fin (N+1)) := (f false)^e + C ((c.val : ℕ) : MvPolynomial T k)*(f true)^d
  obtain ⟨A,B,hA,hB,h⟩ := exists_uniform_height_of_polynomialSpecialization Z
  refine ⟨A+B*(Fintype.card T),by positivity,?_⟩
  intro Q P hQ hP hQ₀ hP₀
  obtain ⟨u,hu,_,hQu⟩ := exists_scalar_normalized_polynomial_coefficients Q hQ₀
  obtain ⟨v,hv,_,hPv⟩ := exists_scalar_normalized_polynomial_coefficients P hP₀
  let g (i : Bool) : MvPolynomial σ k := if i then C v*P else C u*Q
  let x (b : T) := (g b.1).coeff b.2.val
  have hg (i : Bool) : (g i).IsHomogeneous (deg i) := by
    cases i
    · exact hQ.C_mul _
    · exact hP.C_mul _
  have hx (i : Bool) : map (eval x) (f i) = g i := universalCenterCut_specializes deg g hg i
  have hs {W : MvPolynomial σ k} (a : σ →₀ ℕ) :
      logHeight₁ (W.coeff a) ≤ logHeightAff (fun b : W.support ↦ W.coeff b.val) := by
    by_cases hz : W.coeff a = 0
    · rw [hz,logHeight₁_zero]; exact logHeightAff_nonneg _
    · exact logHeight₁_le_logHeightAff _ (⟨a,mem_support_iff.mpr hz⟩ : W.support)
  have hc (b : T) : logHeight₁ (x b) ≤ Q.logHeight + P.logHeight := by
    obtain ⟨i,a⟩ := b
    cases i
    · exact (hs a.val).trans (hQu.trans_le (le_add_of_nonneg_right (MvPolynomial.logHeight_nonneg _)))
    · exact (hs a.val).trans (hPv.trans_le (le_add_of_nonneg_left (MvPolynomial.logHeight_nonneg _)))
  have ht : logHeightAff x ≤ (Fintype.card T : ℝ)*(Q.logHeight + P.logHeight) := by
    refine (logHeightAff_le_sum_logHeight₁ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using (Finset.sum_le_sum (s := (univ : Finset T))
      (g := fun _ ↦ Q.logHeight+P.logHeight) (fun b _ ↦ hc b))
  refine ⟨u,v,hu,hv,?_⟩
  intro c hcN
  let i : Fin (N+1) := ⟨c,by omega⟩
  let W := (C u * Q)^e + C (c : k)*(C v * P)^d
  have hW : map (eval x) (Z i) = W := by
    simp only [Z,map_add,map_pow,map_mul,map_natCast,hx]
    rfl
  have ha := (h x).2 (fun _ : W.support ↦ i) Subtype.val
  simp only [hW] at ha
  have hw : W.logHeight ≤ logHeightAff (fun b : W.support ↦ W.coeff b.val) := by
    rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.mulHeight_eq_support,
      ← Height.logHeight_eq_log_mulHeight]
    exact Height.logHeight_le_logHeightAff _
  refine (hw.trans ha).trans ((add_le_add_right (mul_le_mul_of_nonneg_left ht hB) A).trans ?_)
  have hq := MvPolynomial.logHeight_nonneg Q
  have hp := MvPolynomial.logHeight_nonneg P
  have hcard : 0 ≤ (Fintype.card T : ℝ) := by positivity
  nlinarith [mul_nonneg hA (add_nonneg hq hp), mul_nonneg hB hcard]

/-- A projective cut through the selected component extends to a proper
cut on all competing components. The new form has bounded coefficient
height and preserves the entire prescribed zero set on the selected one. -/
theorem exists_bounded_component_preserving_cut {k σ ι : Type*} [Field k] [NumberField k]
    [Fintype σ] [Fintype ι] (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Q P : MvPolynomial σ k, Q.IsHomogeneous d → P.IsHomogeneous e →
      P ≠ 0 → ∀ (p : Ideal (MvPolynomial σ k)) [p.IsPrime], Q ∉ p → P ∈ p →
      ∀ (J : ι → Ideal (MvPolynomial σ k)) [∀ i, (J i).IsPrime], (∀ i, P ∉ J i) →
      ∃ G : MvPolynomial σ k, G.IsHomogeneous (d*e) ∧
        G.logHeight ≤ B * (1 + Q.logHeight + P.logHeight) ∧ G ∉ p ∧ (∀ i, G ∉ J i) ∧
        ∀ m : Ideal (MvPolynomial σ k), ∀ [m.IsPrime], p ≤ m → (G ∈ m ↔ Q ∈ m) := by
  obtain ⟨B,hB,h⟩ := exists_uniform_normalized_pencil_height (k := k) (σ := σ) d e (Fintype.card ι)
  refine ⟨B,hB,?_⟩
  intro Q P hQ hP hP₀ p _ hQp hPp J _ hPJ
  have hQ₀ : Q ≠ 0 := fun h ↦ hQp (h ▸ p.zero_mem)
  obtain ⟨u,v,hu,hv,hbound⟩ := h Q P hQ hP hQ₀ hP₀
  have hmem {a : k} (ha : a ≠ 0) (W : MvPolynomial σ k) (m : Ideal (MvPolynomial σ k)) :
      C a*W ∈ m ↔ W ∈ m := by
    rw [← smul_eq_C_mul]
    exact (m.restrictScalars k).smul_mem_iff ha
  obtain ⟨c,hc,hG,hp,hJ,hm⟩ := exists_homogeneous_component_pencil hd he (C u*Q) (C v*P)
    (hQ.C_mul _) (hP.C_mul _) p (fun h ↦ hQp ((hmem hu Q p).mp h)) ((hmem hv P p).mpr hPp)
    J (fun i h ↦ hPJ i ((hmem hv P (J i)).mp h))
  exact ⟨_,hG,hbound c hc,hp,hJ,fun m _ hpm ↦ (hm m hpm).trans (hmem hu Q m)⟩

end GonalityDensity

#print axioms GonalityDensity.exists_bounded_component_preserving_cut
