import DensityMordellLangSelectedTraceMatrix
import DensityMordellLangTraceWordHeight
import DensityMordellLangHypersurfaceFibre

namespace GonalityDensity

set_option maxHeartbeats 800000

open Matrix MvPolynomial Finset Height AdmissibleAbsValues

/-- Polynomial traces of scaled multiplication words give the finite exact
coefficient matrix on one selected residue, with a linear row height bound. -/
theorem exists_selected_traceWordRows
    {k A I B σ J : Type*} [Field k] [NumberField k] {r : ℕ}
    [CommRing A] [Algebra (FractionRing (MvPolynomial (Fin r) k)) A]
    [Module.Finite (FractionRing (MvPolynomial (Fin r) k)) A]
    [Fintype I] [DecidableEq I] [Fintype B] [Fintype J]
    (p : MaximalSpectrum A) (C : A)
    (u : B → A)
    (hExact : ∀ z : A, Ideal.Quotient.mk p.asIdeal z = 0 ↔
      ∀ i, Algebra.trace (FractionRing (MvPolynomial (Fin r) k)) A (C * z * u i) = 0)
    (x : σ → A) (w : J → List σ) (D : ℕ) (hw : ∀ j, (w j).length = D)
    (b : Module.Basis I (FractionRing (MvPolynomial (Fin r) k)) A)
    (d₀ d₁ : MvPolynomial (Fin r) k) (d₂ : B → MvPolynomial (Fin r) k)
    (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : ∀ i, d₂ i ≠ 0)
    (M : (Unit ⊕ σ ⊕ B) → Matrix I I (MvPolynomial (Fin r) k))
    (hM : let R := MvPolynomial (Fin r) k
      let K := FractionRing R
      let f := algebraMap R K
      let T z := LinearMap.toMatrix b b (Algebra.lmul K A z)
      let y : Unit ⊕ σ ⊕ B → A :=
        Sum.elim (fun _ ↦ f d₀ • C) (Sum.elim (fun l ↦ f d₁ • x l) (fun i ↦ f (d₂ i) • u i))
      ∀ j, f.mapMatrix (M j) = T (y j))
    {U : Type*} [Finite U] (v : U → k)
    (hv : ∀ l i j a, (M l i j).coeff a = 0 ∨ ∃ s, (M l i j).coeff a = v s)
    (S : ℕ) (hS : ∀ l i j, (M l i j).support.card ≤ S) :
    let R := MvPolynomial (Fin r) k
    let K := FractionRing R
    ∃ (m : Type) (_ : Fintype m) (N : Matrix m J k),
      (∀ i, Height.logHeightAff (N.row i) ≤
        totalWeight k * Real.log (max 1 (Fintype.card I : ℕ)) +
        (D+2) * (totalWeight k * Real.log (max 1 (Fintype.card I * S : ℕ)) + Height.logHeightAff v)) ∧
      ∀ c : J → k, N *ᵥ c = 0 ↔
        Ideal.Quotient.mk p.asIdeal
          (∑ l, (algebraMap R K (MvPolynomial.C (c l))) • ((w l).map x).prod) = 0 := by
  intro R K
  classical
  let f := algebraMap R K
  let T : A →ₐ[K] Matrix I I K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul K A)
  let W (i : B) (j : J) : List (Unit ⊕ σ ⊕ B) :=
    [.inl ()] ++ (w j).map (fun l ↦ .inr (.inl l)) ++ [.inr (.inr i)]
  let P (i : B) (l : J) := ((W i l).map M).prod.trace
  let E := univ.biUnion (fun q : B × J ↦ (P q.1 q.2).support)
  let m := Fin (Fintype.card (B × E))
  let e : B × E ≃ m := Fintype.equivFin _
  let N : Matrix m J k := fun a l ↦ (P (e.symm a).1 l).coeff (e.symm a).2.val
  have hW (i : B) (l : J) : (W i l).length = D+2 := by simp [W,hw]
  have hex (l : List σ) : f.mapMatrix ((l.map (fun j ↦ M (.inr (.inl j)))).prod) =
      T ((f d₁)^l.length • (l.map x).prod) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons,List.prod_cons,map_mul,ih,hM]
      change T (f d₁ • x j) * T (f d₁ ^ l.length • (l.map x).prod) = _
      rw [← map_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        List.length_cons,List.map_cons,List.prod_cons,pow_succ']
  have hp (i : B) (l : J) : f (P i l) =
      (T (f d₀ • C) * T ((f d₁)^D • ((w l).map x).prod) * T (f (d₂ i) • u i)).trace := by
    change f (((W i l).map M).prod.trace) = _
    have hm (Q : Matrix I I R) : f Q.trace = (f.mapMatrix Q).trace := by simp [Matrix.trace,map_sum]
    rw [hm]
    apply congrArg Matrix.trace
    simp only [W,List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one,map_mul,List.map_map]
    change f.mapMatrix (M (.inl ())) *
      f.mapMatrix (((w l).map (fun j ↦ M (.inr (.inl j)))).prod) *
      f.mapMatrix (M (.inr (.inr i))) = _
    rw [hex,hw,show f.mapMatrix (M (.inl ())) = T (f d₀ • C) from hM (.inl ()),
      show f.mapMatrix (M (.inr (.inr i))) = T (f (d₂ i) • u i) from hM (.inr (.inr i))]
  have hnz (d : R) (hd : d ≠ 0) : f d ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective R K)).2 hd
  refine ⟨m,inferInstance,N,fun i ↦ ?_,fun c ↦ ?_⟩
  · have hh := logHeightAff_trace_word_coefficients_le M v hv S hS
      (W (e.symm i).1) (fun _ ↦ (e.symm i).2.val) (D+2) (fun j ↦ (hW _ j).le)
    change Height.logHeightAff (fun l ↦ (P (e.symm i).1 l).coeff (e.symm i).2.val) ≤ _
    convert hh using 1
    push_cast
    ring
  · have htest := sum_eq_zero_at_component_iff_traceMatrix_rows_of_exact_test p C u hExact b
      (fun l ↦ ((w l).map x).prod) (f d₀) ((f d₁)^D) (fun i ↦ f (d₂ i))
      (hnz _ hd₀) (pow_ne_zero _ (hnz _ hd₁)) (fun i ↦ hnz _ (hd₂ i))
      (fun l ↦ f (MvPolynomial.C (c l)))
    dsimp only at htest
    rw [htest]
    have hsum (i : B) : ∑ l, f (MvPolynomial.C (c l)) *
        (T (f d₀ • C) * T ((f d₁)^D • ((w l).map x).prod) * T (f (d₂ i) • u i)).trace =
        f (∑ l, MvPolynomial.C (c l) * P i l) := by
      simp only [map_sum,map_mul,hp]
    change N *ᵥ c = 0 ↔ ∀ i : B, (∑ l, f (MvPolynomial.C (c l)) *
        (T (f d₀ • C) * T ((f d₁)^D • ((w l).map x).prod) * T (f (d₂ i) • u i)).trace) = 0
    simp only [hsum, map_eq_zero_iff f (IsFractionRing.injective R K)]
    have hc (i : B) (a : Fin r →₀ ℕ) :
        (∑ l, MvPolynomial.C (c l) * P i l).coeff a = ∑ l, c l * (P i l).coeff a := by
      simp [MvPolynomial.coeff_sum,coeff_C_mul]
    have hr (i : m) : (N *ᵥ c) i = ∑ l, c l * (P (e.symm i).1 l).coeff (e.symm i).2.val := by
      change (∑ l, (P (e.symm i).1 l).coeff (e.symm i).2.val * c l) = _
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    constructor
    · intro h i
      apply MvPolynomial.ext
      intro a
      rw [hc, MvPolynomial.coeff_zero]
      by_cases ha : a ∈ E
      · let idx : m := e (i,⟨a,ha⟩)
        have hidx : (N *ᵥ c) idx = 0 := congrFun h idx
        rw [hr] at hidx
        have hE : e.symm idx = (i, ⟨a,ha⟩) := e.symm_apply_apply _
        rw [hE] at hidx
        exact hidx
      · apply Finset.sum_eq_zero
        intro l _
        have hh : a ∉ (P i l).support := fun hm ↦ ha (mem_biUnion.mpr ⟨(i,l),mem_univ _,hm⟩)
        rw [notMem_support_iff.mp hh,mul_zero]
    · intro h
      funext i
      rw [hr, ← hc, h, MvPolynomial.coeff_zero]
      rfl

end GonalityDensity

#print axioms GonalityDensity.exists_selected_traceWordRows
