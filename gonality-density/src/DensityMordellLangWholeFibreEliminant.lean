import DensityMordellLangMacaulayMinor
import DensityMordellLangMultivariateFactorHeight

/-! # Eliminating a finite fibre from the original equations -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Polynomial Nat

variable {k K σ ι : Type*} [Field k] [Field K] {n : ℕ}

/-- The first coordinate in the parameter polynomial is the norm
variable. All remaining coordinates are sent to the parameter field. -/
noncomputable def normVariableMap [Algebra (MvPolynomial (Fin n) k) K] :
    MvPolynomial (Fin (n + 1)) k →+* K[X] :=
  (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin n) k) K)).comp
    (finSuccEquiv k n).toRingEquiv.toRingHom

/-- View the cuts as equations in the fibre variables over the parameter field. -/
noncomputable def parameterFibreEquation [Algebra (MvPolynomial (Fin n) k) K]
    (p : MvPolynomial (σ ⊕ Fin n) k) : MvPolynomial σ K :=
  map (algebraMap (MvPolynomial (Fin n) k) K) (sumAlgEquiv k σ (Fin n) p)

private theorem lift_cut_specializes [Algebra (MvPolynomial (Fin n) k) K]
    (p : MvPolynomial (σ ⊕ Fin n) k) :
    map (normVariableMap (K := K)) (sumAlgEquiv k σ (Fin (n+1)) (rename (Sum.map id Fin.succ) p)) =
      map Polynomial.C (parameterFibreEquation (K := K) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [parameterFibreEquation, normVariableMap, finSuccEquiv_apply]
  | add p q hp hq => simpa only [map_add, parameterFibreEquation] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    cases i <;> simp [parameterFibreEquation, normVariableMap, finSuccEquiv_X_succ] at hp ⊢ <;> simp [hp]

/-- Every column is either a renamed original equation or the equation
of the graph of the chosen coordinate. The row selection and shifts
are performed only in the eliminated variables. -/
noncomputable def projectionColumnEquations
    (f : ι → MvPolynomial (σ ⊕ Fin n) k) (v : σ)
    (s : Finset (ι × (σ →₀ ℕ))) (d : Finset (σ →₀ ℕ)) :
    (s ⊕ d) → MvPolynomial (σ ⊕ Fin (n+1)) k :=
  Sum.elim (fun t ↦ rename (Sum.map id Fin.succ) (f t.val.1))
    (fun _ ↦ X (.inr 0) - X (.inl v))

/-- Specializing the columns to the parameter field produces the multiplication pencil. -/
theorem projectionColumns_map [Algebra (MvPolynomial (Fin n) k) K]
    (f : ι → MvPolynomial (σ ⊕ Fin n) k) (v : σ)
    (s : Finset (ι × (σ →₀ ℕ))) (d : Finset (σ →₀ ℕ))
    (row : (s ⊕ d) → σ →₀ ℕ) :
    let ψ := normVariableMap (k := k) (K := K) (n := n)
    let L := Matrix.of fun (i : s ⊕ d) (t : s) ↦
      (monomial t.val.2 1 * parameterFibreEquation (K := K) (f t.val.1)).coeff (row i)
    let U := Matrix.of fun (i : s ⊕ d) (j : d) ↦ (monomial j.val (1 : K)).coeff (row i)
    let V := Matrix.of fun (i : s ⊕ d) (j : d) ↦ (X v * monomial j.val (1 : K)).coeff (row i)
    (macaulayMatrix (projectionColumnEquations f v s d) row (Sum.elim (fun t ↦ t.val.2) Subtype.val)).map ψ =
      Matrix.fromCols (L.map Polynomial.C) ((Polynomial.X : K[X]) • U.map Polynomial.C - V.map Polynomial.C) := by
  classical
  intro ψ L U V
  apply Matrix.ext
  intro i j
  cases j with
  | inl j =>
    simp only [Matrix.map_apply, Matrix.fromCols_apply_inl, macaulayMatrix, Matrix.of_apply,
      Sum.elim_inl, projectionColumnEquations, L]
    rw [← MvPolynomial.coeff_map ψ, ← MvPolynomial.coeff_map Polynomial.C]
    simp only [map_mul, map_monomial, map_one, ψ, lift_cut_specializes]
  | inr j =>
    simp only [Matrix.map_apply, Matrix.fromCols_apply_inr, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, macaulayMatrix, Matrix.of_apply, Sum.elim_inr, projectionColumnEquations, U, V]
    have hψ : ψ (X 0) = Polynomial.X := by
      change ((finSuccEquiv k n) (X 0)).map _ = _
      simp [finSuccEquiv_X_zero]
    rw [← MvPolynomial.coeff_map ψ, ← MvPolynomial.coeff_map Polynomial.C,
      ← MvPolynomial.coeff_map Polynomial.C]
    simp only [map_mul, map_sub, map_monomial, map_one, sumAlgEquiv_X_inr, sumAlgEquiv_X_inl,
      map_C, hψ, map_X, mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    rw [mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul, mul_comm _ (X v)]

/-- Arithmetic bounds for a fixed choice of Macaulay rows and columns. -/
def WholeFibreEliminantBoundsForMinor [NumberField k] [Algebra (MvPolynomial (Fin n) k) K]
    [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPolynomial (σ ⊕ Fin n) k) (v : σ)
    [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range (fun i ↦
      parameterFibreEquation (K := K) (f i))))]
    (s : Finset (ι × (σ →₀ ℕ))) (d : Finset (σ →₀ ℕ))
    (row : (s ⊕ d) ↪ (σ →₀ ℕ)) : Prop :=
    let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (f i)))
    let C := MvPolynomial σ K ⧸ I
    let a := Ideal.Quotient.mk I (X v)
    let P := projectionColumnEquations f v s d
    let shift := Sum.elim (fun t : s ↦ t.val.2) (fun j : d ↦ j.val)
    let D := (macaulayMatrix P row shift).det
    Associated (normVariableMap (K := K) D) (Algebra.lsmul K K C a).charpoly ∧
    (∀ (u : σ → ℕ) (w : Fin (n+1) → ℕ), D.weightedTotalDegree w ≤
      (∑ j, ((P j).weightedTotalDegree (Sum.elim u w) + Finsupp.weight u (shift j))) -
        ∑ i, Finsupp.weight u (row i)) ∧
    D.logHeight ≤ ∑ j, (P j).logHeight + totalWeight k *
      (∑ j, Real.log #(P j).support) ∧
    ∀ H : MvPolynomial (Fin (n+1)) k, ((finSuccEquiv k n) H).IsPrimitive →
      Associated (normVariableMap (K := K) H) (Algebra.lsmul K K C a).charpoly →
      H ∣ D ∧ H.logHeight ≤ ∑ j, (P j).logHeight + totalWeight k *
        (∑ j, Real.log #(P j).support) +
        Module.finrank ℚ k * (2 * ∑ j, ∑ l, (P l).degreeOf (.inr j) : ℕ) * Real.log 2

/-- Quantitative determinant presentation of the whole-fibre characteristic
polynomial. Rows and shifted input equations are part of the conclusion. -/
def HasWholeFibreEliminantBounds [NumberField k] [Algebra (MvPolynomial (Fin n) k) K]
    [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPolynomial (σ ⊕ Fin n) k) (v : σ)
    [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range (fun i ↦
      parameterFibreEquation (K := K) (f i))))] : Prop :=
    ∃ (s : Finset (ι × (σ →₀ ℕ))) (d : Finset (σ →₀ ℕ)) (row : (s ⊕ d) ↪ (σ →₀ ℕ)),
      WholeFibreEliminantBoundsForMinor (K := K) f v s d row

private theorem wholeFibre_eliminant_of_macaulay_minor
    [NumberField k] [Algebra (MvPolynomial (Fin n) k) K] [IsFractionRing (MvPolynomial (Fin n) k) K]
    [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPolynomial (σ ⊕ Fin n) k) (v : σ)
    [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range (fun i ↦
      parameterFibreEquation (K := K) (f i))))]
    (s : Finset (ι × (σ →₀ ℕ))) (d : Finset (σ →₀ ℕ))
    (row : (s ⊕ d) ↪ (σ →₀ ℕ)) (Q : Matrix s d K) :
    let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (f i)))
    let C := MvPolynomial σ K ⧸ I
    ∀ (b : Module.Basis d K C),
    let Rel := Matrix.of fun (i : s ⊕ d) (j : s) ↦
      (monomial j.val.2 1 * parameterFibreEquation (K := K) (f j.val.1)).coeff (row i)
    let U := Matrix.of fun (i : s ⊕ d) (j : d) ↦ (monomial j.val (1 : K)).coeff (row i)
    let V := Matrix.of fun (i : s ⊕ d) (j : d) ↦ (X v * monomial j.val (1 : K)).coeff (row i)
    (Matrix.fromCols Rel U).det ≠ 0 →
    V = Rel * Q + U * ((Algebra.lsmul K K C (Ideal.Quotient.mk I (X v))).toMatrix b b) →
    WholeFibreEliminantBoundsForMinor (K := K) f v s d row := by
  classical
  intro I C b Rel U V hind hred
  unfold WholeFibreEliminantBoundsForMinor
  intro I' C' a
  let M := (Algebra.lsmul K K C a).toMatrix b b
  let ψ := normVariableMap (k := k) (K := K) (n := n)
  intro P shift D
  have hn : ∀ j, P j ≠ 0 := by
    rintro (t | j)
    · have hft : f t.val.1 ≠ 0 := by
        intro hz
        apply hind
        apply Matrix.det_eq_zero_of_column_eq_zero (Sum.inl t)
        intro i
        change (monomial t.val.2 1 * parameterFibreEquation (K := K) (f t.val.1)).coeff (row i) = 0
        simp [hz, parameterFibreEquation]
      exact (map_ne_zero_iff _ (rename_injective _ (Sum.map_injective.mpr
        ⟨Function.injective_id, Fin.succ_injective _⟩))).mpr hft
    · exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne (by simp))
  have hcols := projectionColumns_map (K := K) f v s d row
  have he : ψ D = Polynomial.C (Matrix.fromCols Rel U).det * M.charpoly := by
    change ψ (macaulayMatrix P row shift).det = _
    rw [ψ.map_det, RingHom.mapMatrix_apply, hcols]
    exact macaulay_pencil_det Rel U V Q M hred
  have hχ : M.charpoly = (Algebra.lsmul K K C a).charpoly :=
    (Algebra.lsmul K K C a).charpoly_toMatrix b
  refine ⟨?_, macaulay_det_weighted_degree P row shift, macaulay_det_logHeight_of_injective P hn row shift, ?_⟩
  · rw [← hχ]
    change Associated (ψ D) _
    rw [he]
    exact associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hind).map Polynomial.C)
  · intro H hp hH
    rw [← hχ] at hH
    obtain ⟨hd, _, _⟩ := primitive_wholeFibre_bound_of_macaulay_minor k K C a b
      P hn row shift Rel U V Q hind hred hcols H hp hH
    have hD : D ≠ 0 := by
      intro hz
      rw [hz, map_zero] at he
      exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hind) M.charpoly_monic.ne_zero) he.symm
    have h := factor_height_with_multiplicity_le_partial_degrees H D (e := 1)
      (fun hz ↦ hp.ne_zero (by simp [hz])) hD (by simpa only [pow_one] using hd)
    rw [Nat.cast_one, one_mul] at h
    refine ⟨hd, h.trans ?_⟩
    gcongr
    · exact macaulay_det_logHeight_of_injective P hn row shift
    · exact macaulay_det_degreeOf P row shift _

/-- Any finite affine fibre of the input polynomial system admits a
nonzero determinant representing its entire coordinate characteristic
polynomial over the parameter field. The multidegree and height bounds
only use the displayed monomial rows and shifts and the original equations,
with the single extra graph equation. -/
theorem exists_wholeFibre_eliminant_of_finite_cuts
    [NumberField k] [Algebra (MvPolynomial (Fin n) k) K] [IsFractionRing (MvPolynomial (Fin n) k) K]
    [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPolynomial (σ ⊕ Fin n) k) (v : σ)
    [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range (fun i ↦
      parameterFibreEquation (K := K) (f i))))] :
    HasWholeFibreEliminantBounds (K := K) f v := by
  classical
  unfold HasWholeFibreEliminantBounds
  obtain ⟨d,b,s,row,Q,_,hind,hred⟩ := exists_macaulay_minor_of_finite_quotient
    (fun i ↦ parameterFibreEquation (K := K) (f i)) (X v)
  exact ⟨s, d, row, wholeFibre_eliminant_of_macaulay_minor f v s d row Q b hind hred⟩

/-- A filtered presentation gives an eliminant whose cut columns, graph
columns and monomial rows belong to the prescribed pools. -/
theorem exists_wholeFibre_eliminant_of_filtered_cuts
    [NumberField k] [Algebra (MvPolynomial (Fin n) k) K] [IsFractionRing (MvPolynomial (Fin n) k) K]
    [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPolynomial (σ ⊕ Fin n) k) (v : σ)
    [Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range (fun i ↦
      parameterFibreEquation (K := K) (f i))))] :
    let g i := parameterFibreEquation (K := K) (f i)
    let I := Ideal.span (Set.range g)
    ∀ (B T : Set (σ →₀ ℕ)) (S : Set (ι × (σ →₀ ℕ))),
    Submodule.span K ((fun t ↦ Ideal.Quotient.mk I (monomial t 1)) '' B) = ⊤ →
    B ⊆ T →
    (∀ t ∈ S, ↑(monomial t.2 1 * g t.1).support ⊆ T) →
    (∀ q : MvPolynomial σ K, ↑q.support ⊆ T → q ∈ I →
      q ∈ Submodule.span K ((fun t : ι × (σ →₀ ℕ) ↦ monomial t.2 1 * g t.1) '' S)) →
    (∀ t ∈ B, ↑(X v * monomial t (1 : K)).support ⊆ T) →
    ∃ (s : Finset (ι × (σ →₀ ℕ))) (d : Finset (σ →₀ ℕ)) (row : (s ⊕ d) ↪ (σ →₀ ℕ)),
      (↑d ⊆ B) ∧ (↑s ⊆ S) ∧ (∀ i, row i ∈ T) ∧
      WholeFibreEliminantBoundsForMinor (K := K) f v s d row := by
  intro g I B T S hB hBT hS htrunc hx
  obtain ⟨d,b,s,row,Q,hd,hs,hrow,_,hind,hred⟩ :=
    exists_macaulay_minor_of_filtered_quotient g (X v) B T S hB hBT hS htrunc hx
  exact ⟨s, d, row, hd, hs, hrow,
    wholeFibre_eliminant_of_macaulay_minor f v s d row Q b hind hred⟩

end GonalityDensity

#print axioms GonalityDensity.exists_wholeFibre_eliminant_of_finite_cuts

#print axioms GonalityDensity.exists_wholeFibre_eliminant_of_filtered_cuts
#print axioms GonalityDensity.projectionColumns_map
