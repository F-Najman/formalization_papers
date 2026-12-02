import DensityMordellLangSelectedMinimalPolynomial
import DensityMordellLangProjectiveBlockEquation

namespace GonalityDensity

open MvPolynomial TauCeti

/-- View the retained variable and the parameter variables in the
original affine coordinate algebra. -/
theorem aeval_normVariableMap_eq_aeval_coordinates
    {k A : Type*} [Field k] {r : ℕ} [CommRing A] [Algebra k A]
    [Algebra (MvPolynomial (Fin r) k) A] [IsScalarTower k (MvPolynomial (Fin r) k) A]
    [Algebra (FractionRing (MvPolynomial (Fin r) k)) A]
    [IsScalarTower (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k)) A]
    (t : A) (F : MvPolynomial (Fin (r+1)) k) :
    Polynomial.aeval t (normVariableMap (K := FractionRing (MvPolynomial (Fin r) k)) F) =
      MvPolynomial.aeval (Fin.cases t
        (fun i ↦ algebraMap (MvPolynomial (Fin r) k) A (X i))) F := by
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  let g : MvPolynomial (Fin (r+1)) k →+* A :=
    (Polynomial.aeval t).toRingHom.comp (normVariableMap (K := K))
  let h : MvPolynomial (Fin (r+1)) k →+* A :=
    (MvPolynomial.aeval (Fin.cases t (fun i ↦ algebraMap R A (X i)))).toRingHom
  have he : g = h := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change Polynomial.aeval t (normVariableMap (K := K) (C a)) =
        MvPolynomial.aeval (Fin.cases t (fun i ↦ algebraMap R A (X i))) (C a)
      have hc : normVariableMap (K := K) (C a : MvPolynomial (Fin (r+1)) k) =
          Polynomial.C (algebraMap R K (C a)) := by
        change Polynomial.map (algebraMap R K) (finSuccEquiv k r (C a)) = _
        rw [show finSuccEquiv k r (C a) = Polynomial.C (C a : R) by
          exact (finSuccEquiv k r).commutes a, Polynomial.map_C]
      rw [hc,Polynomial.aeval_C,MvPolynomial.aeval_C,
        ← IsScalarTower.algebraMap_apply R K A,
        show (C a : R) = algebraMap k R a from rfl, ← IsScalarTower.algebraMap_apply k R A]
    · intro i
      change Polynomial.aeval t (normVariableMap (K := K) (X i)) =
        MvPolynomial.aeval (Fin.cases t (fun i ↦ algebraMap R A (X i))) (X i)
      change Polynomial.aeval t (Polynomial.map (algebraMap R K) (finSuccEquiv k r (X i))) = _
      rw [MvPolynomial.aeval_X]
      cases i using Fin.cases with
      | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
      | succ i =>
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.aeval_C,
          ← IsScalarTower.algebraMap_apply R K A]
        rfl
  exact DFunLike.congr_fun he F

/-- Substituting affine linear forms into a separator equation and
homogenizing with the chosen chart denominator preserves its zero and
nonzero evaluations and introduces no height cost in the homogenization. -/
theorem exists_homogenized_linear_pullback
    {k α : Type*} [Field k] [NumberField k] {m : ℕ}
    (i : Fin (m+1)) (F : MvPolynomial α k) (b : α → MvPolynomial (Fin m) k)
    (hb : ∀ j, (b j).totalDegree ≤ 1) (hF : MvPolynomial.aeval b F ≠ 0) :
    ∃ (H : MvPolynomial (Fin (m+1)) k) (d : ℕ),
      H.IsHomogeneous d ∧ H.totalDegree = d ∧ d ≤ F.totalDegree ∧
      H.logHeight = (MvPolynomial.aeval b F).logHeight ∧
      ∀ {L : Type*} [Field L] [Algebra k L] (a : Fin (m+1) → L), a i ≠ 0 →
        (MvPolynomial.aeval a H = 0 ↔
          MvPolynomial.aeval
            (fun j ↦ MvPolynomial.aeval (fun l ↦ a (i.succAbove l) / a i) (b j)) F = 0) := by
  let Q := MvPolynomial.aeval b F
  obtain ⟨H,hH,hD,hHeight,hEq⟩ := exists_projectiveBlock_homogeneous_equation i Q hF
  have hd : Q.totalDegree ≤ F.totalDegree := by
    have hh := totalDegree_aeval_le (D := 1) F (fun j _ ↦ hb j)
    simpa using hh
  refine ⟨H,Q.totalDegree,hH,hD,hd,hHeight,?_⟩
  intro L _ _ a ha
  rw [aeval_projectiveBlock_eq_zero_iff i hH a ha,hEq]
  let g : MvPolynomial (Fin m) k →ₐ[k] L := MvPolynomial.aeval (fun l ↦ a (i.succAbove l) / a i)
  have he : g.comp (MvPolynomial.aeval b) = MvPolynomial.aeval (fun j ↦ g (b j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  change (g.comp (MvPolynomial.aeval b)) F = 0 ↔ _
  rw [he]

end GonalityDensity

#print axioms GonalityDensity.aeval_normVariableMap_eq_aeval_coordinates
#print axioms GonalityDensity.exists_homogenized_linear_pullback
