import DensityMordellLangUniformHomogeneousCoordinateEliminants

/-! # The whole generic fibre maps to a selected integral chart field -/

namespace GonalityDensity

open MvPolynomial Height

/-- The selected component's actual chart coordinate values satisfy the
generic equations of every containing cutting scheme, including nonreduced ones. -/
theorem parameterFibreEquation_aeval_of_chart
    {k A L σ : Type*} [Field k] {r : ℕ}
    [CommRing A] [Algebra k A] [Algebra (MvPolynomial (Fin r) k) A]
    [IsScalarTower k (MvPolynomial (Fin r) k) A]
    [Field L] [Algebra k L] [Algebra (MvPolynomial (Fin r) k) L]
    [Algebra (FractionRing (MvPolynomial (Fin r) k)) L]
    [IsScalarTower k (MvPolynomial (Fin r) k) L]
    [IsScalarTower (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k)) L]
    (e : A →ₐ[MvPolynomial (Fin r) k] L) (y : σ → A)
    (F : MvPolynomial (σ ⊕ Fin r) k) :
    MvPolynomial.aeval (e ∘ y)
        (parameterFibreEquation (K := FractionRing (MvPolynomial (Fin r) k)) F) =
      e (MvPolynomial.aeval (Sum.elim y (fun i => algebraMap (MvPolynomial (Fin r) k) A (X i))) F) := by
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  let t (i : Fin r) : L := algebraMap R L (X i)
  have heval : (e.restrictScalars k).comp (MvPolynomial.aeval
      (Sum.elim y (fun i => algebraMap R A (X i)))) =
      MvPolynomial.aeval (Sum.elim (e ∘ y) t) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    cases i with
    | inl i => rfl
    | inr i => exact e.commutes (X i)
  rw [show e (MvPolynomial.aeval (Sum.elim y (fun i => algebraMap R A (X i))) F) =
      MvPolynomial.aeval (Sum.elim (e ∘ y) t) F from AlgHom.congr_fun heval F]
  induction F using MvPolynomial.induction_on with
  | C a =>
      simp only [parameterFibreEquation, sumAlgEquiv_C_inl, map_C, MvPolynomial.aeval_C]
      change algebraMap K L (algebraMap R K (C a)) = algebraMap k L a
      rw [← IsScalarTower.algebraMap_apply R K L]
      exact IsScalarTower.algebraMap_apply k R L a |>.symm
  | add p q hp hq => simp [parameterFibreEquation, map_add, ← hp, ← hq]
  | mul_X p i hp =>
      cases i with
      | inl j => simp [parameterFibreEquation, sumAlgEquiv_X_inl, ← hp]
      | inr j =>
          simp only [parameterFibreEquation, map_mul, sumAlgEquiv_X_inr, map_C,
            MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inr] at hp ⊢
          rw [hp]
          change _ * algebraMap K L (algebraMap R K (X j)) = _ * t j
          rw [← IsScalarTower.algebraMap_apply R K L]

/-- Every whole-fibre annihilator of a complementary coordinate annihilates
that coordinate in the selected component field. -/
theorem selectedChart_coordinate_annihilator_of_wholeFibre
    {k A L σ ι : Type*} [Field k] {r : ℕ}
    [CommRing A] [Algebra k A] [Algebra (MvPolynomial (Fin r) k) A]
    [IsScalarTower k (MvPolynomial (Fin r) k) A]
    [Field L] [Algebra k L] [Algebra (MvPolynomial (Fin r) k) L]
    [Algebra (FractionRing (MvPolynomial (Fin r) k)) L]
    [IsScalarTower k (MvPolynomial (Fin r) k) L]
    [IsScalarTower (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k)) L]
    (e : A →ₐ[MvPolynomial (Fin r) k] L) (y : σ → A) (F : ι → MvPolynomial (σ ⊕ Fin r) k)
    (hF : ∀ i, MvPolynomial.aeval (Sum.elim y
      (fun j => algebraMap (MvPolynomial (Fin r) k) A (X j))) (F i) = 0)
    (j : σ) (W : MvPolynomial (Fin (r+1)) k)
    (hW : let K := FractionRing (MvPolynomial (Fin r) k)
      let I := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K) (F i)))
      Polynomial.aeval (Ideal.Quotient.mk I (X j)) (normVariableMap (K := K) W) = 0) :
    Polynomial.aeval (e (y j))
      (normVariableMap (K := FractionRing (MvPolynomial (Fin r) k)) W) = 0 := by
  let K := FractionRing (MvPolynomial (Fin r) k)
  let G (i : ι) := parameterFibreEquation (K := K) (F i)
  let I := Ideal.span (Set.range G)
  let f : MvPolynomial σ K →ₐ[K] L := MvPolynomial.aeval (e ∘ y)
  have hf : I ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f (G i) = 0
    exact (parameterFibreEquation_aeval_of_chart e y (F i)).trans (by rw [hF, map_zero])
  let g := Ideal.Quotient.liftₐ I f hf
  have hg : g (Ideal.Quotient.mk I (X j)) = e (y j) := by
    change f (X j) = e (y j)
    exact MvPolynomial.aeval_X _ _
  have hh := congrArg g hW
  rw [map_zero, ← Polynomial.aeval_algHom_apply, hg] at hh
  exact hh

#print axioms selectedChart_coordinate_annihilator_of_wholeFibre

end GonalityDensity
