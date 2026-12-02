import DensityMordellLangQuarticIteration
import DensityMordellLangProjectiveFormulaFromSections

/-! # Quartic presentations on a Veronese embedding -/

namespace GonalityDensity

open MvPolynomial Finset Height
open AlgebraicGeometry

variable {k σ : Type*} [Field k] [Fintype σ]

/-- Every homogeneous form of degree q*m is the restriction of a form of
degree q in the ordered degree-m Veronese coordinates. -/
theorem exists_homogeneous_form_in_veronese_coordinates {m q : ℕ} (P : MvPolynomial σ k)
    (hP : P.IsHomogeneous (q*m)) :
    ∃ Q : MvPolynomial (Fin m → σ) k, Q.IsHomogeneous q ∧
      MvPolynomial.aeval (fun j : Fin m → σ ↦ ∏ i, (X (j i) : MvPolynomial σ k)) Q = P := by
  classical
  have hcard (a : P.support) : Fintype.card (Σ i : σ, Fin (a.val i)) = q*m := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [hP.degree_eq_sum_deg_support a.property,
      ← Finsupp.sum_fintype (f := a.val) (g := fun _ j ↦ j) (fun _ ↦ rfl)]
    rfl
  let e (a : P.support) : Fin q × Fin m ≃ (Σ i : σ, Fin (a.val i)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, hcard])
  let tuple (a : P.support) (i : Fin q) (j : Fin m) : σ := (e a (i,j)).1
  let term (a : P.support) : MvPolynomial (Fin m → σ) k := ∏ i : Fin q, X (tuple a i)
  have ht (a : P.support) : (term a).IsHomogeneous q := by
    simpa [term] using IsHomogeneous.prod (univ : Finset (Fin q)) (fun i ↦ X (tuple a i) : Fin q → MvPolynomial (Fin m → σ) k)
      (fun _ ↦ 1) (fun i _ ↦ isHomogeneous_X k (tuple a i))
  let v (j : Fin m → σ) : MvPolynomial σ k := ∏ i, X (j i)
  have he (a : P.support) : MvPolynomial.aeval v (term a) = ∏ i : σ, (X i : MvPolynomial σ k)^(a.val i) := by
    simp only [term,map_prod,aeval_X,v]
    rw [← Fintype.prod_prod_type (fun z : Fin q × Fin m ↦ (X (tuple a z.1 z.2) : MvPolynomial σ k))]
    have h := Equiv.prod_comp (e a) (fun z : (Σ i : σ, Fin (a.val i)) ↦ (X z.1 : MvPolynomial σ k))
    change (∏ x : Fin q × Fin m, X (e a x).1) = _
    rw [h,Fintype.prod_sigma]
    simp
  refine ⟨∑ a : P.support, C (P.coeff a.val) * term a,IsHomogeneous.sum _ _ _ (fun a _ ↦ (ht a).C_mul _),?_⟩
  change MvPolynomial.aeval v _ = _
  rw [map_sum]
  conv_rhs => rw [P.as_sum, ← Finset.sum_coe_sort]
  apply sum_congr rfl
  intro a _
  rw [map_mul,aeval_C,he,monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

/-- Passing to the Veronese coordinates changes a degree-4m formula into
a quartic formula over the same field. Evaluation of the lifted tuple is
exact before any projective normalization. -/
theorem exists_quartic_forms_for_veronese_map {m : ℕ}
    (P : (Fin m → σ) → MvPolynomial σ k) (hP : ∀ i, (P i).IsHomogeneous (4*m)) :
    ∃ F : (Fin m → σ) → MvPolynomial (Fin m → σ) k,
      (∀ j, (F j).IsHomogeneous 4) ∧ ∀ {K : Type*} [Field K] [Algebra k K] (x : σ → K) (j : Fin m → σ),
        MvPolynomial.aeval (projectivePowerCoordinates m x) (F j) = MvPolynomial.aeval x (P j) := by
  classical
  choose F hhom hrepr using fun j ↦ exists_homogeneous_form_in_veronese_coordinates (P j) (hP j)
  refine ⟨F,hhom,?_⟩
  intro K _ _ x j
  rw [← hrepr j, ← AlgHom.comp_apply]
  congr 1
  ext i
  simp [projectivePowerCoordinates]

end GonalityDensity

#print axioms GonalityDensity.exists_homogeneous_form_in_veronese_coordinates
#print axioms GonalityDensity.exists_quartic_forms_for_veronese_map
