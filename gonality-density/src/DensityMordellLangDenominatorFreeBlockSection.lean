import DensityMordellLangScaledCharpolyIndex
import DensityMordellLangTrailingCharpolyArithmetic
import DensityMordellLangBlockWordSectionIntertwines

namespace GonalityDensity

universe uCoef

open Matrix MvPolynomial Finset Height AdmissibleAbsValues

set_option maxHeartbeats 800000

/-- An actual nonzero polynomial in the projected variables, obtained
from the block section matrices, keeps the full chart ideal membership
of the section. Parameter degree is charged only to its own block. -/
theorem exists_denominatorFree_blockSectionPolynomial
    {k K L A S κ : Type*} {J : Type uCoef} [Field k] [NumberField k] [Field K] [Field L]
    [CommRing A] [IsDomain A] [CommRing S] {r : ℕ}
    [Algebra (MvPolynomial (Fin r) k) A] [Algebra (MvPolynomial (Fin r) k) K]
    [Algebra (MvPolynomial (Fin r) k) L] [Algebra K L]
    [IsScalarTower (MvPolynomial (Fin r) k) K L]
    [Module.Finite K L] [Fintype κ] [DecidableEq κ] [Fintype J]
    {I σ : κ → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (ψ : A →ₐ[MvPolynomial (Fin r) k] L) (hψ : Function.Injective ψ)
    (J₀ : Ideal S) (φ : A →+* S) (u : ∀ i, I i → L)
    (hu : Submodule.span K (Set.range (fun b : ∀ i, I i ↦ ∏ i, u i (b i))) = ⊤)
    (x : ∀ i, σ i → L) (z : A) (hz : z ≠ 0) (hJ : φ z ∈ J₀)
    (M : ∀ i, σ i → Matrix (I i) (I i) (MvPolynomial (Fin r) k))
    (δ : κ → MvPolynomial (Fin r) k)
    (hδ : ∀ i, algebraMap (MvPolynomial (Fin r) k) K (δ i) ≠ 0)
    (hM : let f := algebraMap (MvPolynomial (Fin r) k) K
      ∀ i l j, f (δ i) • (x i l * u i j) = ∑ a, f (M i l a j) • u i a)
    (w : ∀ i, J → List (σ i)) (c : J → k) (d : κ → ℕ)
    (hw : ∀ i j, (w i j).length = d i)
    (hz_eq : let f := algebraMap (MvPolynomial (Fin r) k) K
      ψ z = ∑ j, f (MvPolynomial.C (c j)) • ∏ i, ((w i j).map (x i)).prod)
    (block : Fin r → κ) (E : Fin r → ℕ)
    (hE : ∀ t i l a b, (M i l a b).degreeOf t ≤ (if i = block t then E t else 0))
    {U : κ → Type uCoef} [∀ i, Finite (U i)] (v : ∀ i, U i → k)
    (hV : ∀ i l a b p, (M i l a b).coeff p = 0 ∨ ∃ u, (M i l a b).coeff p = v i u)
    (S₀ : κ → ℕ) (hS : ∀ i l a b, (M i l a b).support.card ≤ S₀ i) :
    let R := MvPolynomial (Fin r) k
    let B := Fintype.card (∀ i, I i)
    let e := fun i ↦ ∑ t : Fin r, (if i = block t then E t else 0)
    let D := ∑ t : Fin r, d (block t) * E t
    let Q : ℝ := max 1 (Fintype.card J : ℕ) *
      ∏ i, (2 : ℝ) ^ (d i * e i) * (max 1 (Fintype.card (I i) * S₀ i : ℕ) : ℝ) ^ d i
    ∃ P : R, P ≠ 0 ∧ φ (algebraMap R A P) ∈ J₀ ∧
      (∀ t, P.degreeOf t ≤ B * (d (block t) * E t)) ∧
      P.logHeight ≤ totalWeight k * (Real.log (Nat.factorial B) +
          B * (Real.log ↑(2^D+1 : ℕ) + Real.log (2*Q))) +
        B * (Height.logHeightAff c + ∑ i, d i * Height.logHeightAff (v i)) := by
  classical
  intro R B e D Q
  let f := algebraMap R K
  let T := blockWordSectionMatrix M w c
  let Δ := ∏ i, δ i ^ d i
  have hΔ : f Δ ≠ 0 := by
    rw [show Δ = _ from rfl, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by rw [map_pow]; exact pow_ne_zero _ (hδ i)
  have hT (b : ∀ i, I i) :
      f Δ • (ψ z * ∏ i, u i (b i)) = ∑ a, f (T a b) • ∏ i, u i (a i) := by
    rw [hz_eq]
    exact blockWordSectionMatrix_represents_section f u x M δ hM w c d hw b
  obtain ⟨hP,hIndex⟩ :=
    trailingCoeff_charpoly_mem_ideal_of_scaled_lift ψ hψ J₀ φ
      (fun b : ∀ i, I i ↦ ∏ i, u i (b i)) hu z hz hJ Δ hΔ T hT
  let P := T.charpoly.trailingCoeff
  have hDegree (t : Fin r) (a b : ∀ i, I i) : (T a b).degreeOf t ≤ d (block t) * E t := by
    refine (degreeOf_blockWordSectionMatrix_le M w c t d
      (fun i ↦ if i = block t then E t else 0) (fun i j ↦ (hw i j).le) (hE t) a b).trans_eq ?_
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
  have hTS (a b : ∀ i, I i) : (T a b).support.card ≤ 2^D :=
    (card_support_le_two_pow _).trans (Nat.pow_le_pow_right (by decide)
      (Finset.sum_le_sum (fun t _ ↦ hDegree t a b)))
  let W (i : κ) := 2 ^ (d i * e i)
  have hW (i : κ) : 1 ≤ W i := Nat.one_le_pow _ _ (by decide)
  have hWS (i : κ) (j : J) (a b : I i) : (((w i j).map (M i)).prod a b).support.card ≤ W i := by
    refine (card_support_le_two_pow _).trans (Nat.pow_le_pow_right (by decide) ?_)
    change _ ≤ d i * ∑ t : Fin r, (if i = block t then E t else 0)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦
      (degreeOf_matrix_word_le (M i) t _ (hE t i) _ a b).trans
        (Nat.mul_le_mul_right _ (hw i j).le)
  obtain ⟨hQ,hArch,hNonarch⟩ := local_coeff_blockWordSectionMatrix_le M w c v hV d S₀ W
    (fun i j ↦ (hw i j).le) hS hW hWS
  let Index : Option κ → Type _ := fun b ↦ b.elim J U
  letI (b : Option κ) : Finite (Index b) := by cases b <;> dsimp [Index] <;> infer_instance
  let values (b : Option κ) : Index b → k := by
    cases b with
    | none => exact c
    | some i => exact v i
  let deg : Option κ → ℕ := fun b ↦ b.elim 1 d
  have hTuple (a : AbsoluteValue k ℝ) :
      (∏ b : Option κ, max (⨆ i, a (values b i)) 1 ^ deg b) =
        max (⨆ i, a (c i)) 1 * ∏ i, max (⨆ u, a (v i u)) 1 ^ d i := by
    rw [Fintype.prod_option]
    simp [deg,values]
    rfl
  have hQ' : 1 ≤ Q := by simpa [Q,W,Nat.cast_pow] using hQ
  have hHeight := logHeight_trailingCharpoly_le_of_mixed_local_bound T values deg Q hQ'
    (2^D) hTS (fun a _ i j p ↦ ?_) (fun a i j p ↦ ?_)
  · refine ⟨P,hP,hIndex,fun t ↦ degreeOf_trailingCharpoly_le T _ (fun a b t ↦ hDegree t a b) t,?_⟩
    have hsum : (∑ i : Option κ, (deg i : ℝ) * Height.logHeightAff (values i)) =
        Height.logHeightAff c + ∑ i, d i * Height.logHeightAff (v i) := by
      rw [Fintype.sum_option]
      change (1 : ℝ) * Height.logHeightAff c + (∑ i, d i * Height.logHeightAff (v i)) = _
      rw [one_mul]
    rw [hsum] at hHeight
    exact hHeight
  · rw [hTuple]
    simpa [Q,W,Nat.cast_pow] using hArch a i j p
  · rw [hTuple]
    exact hNonarch a i j p

end GonalityDensity

#print axioms GonalityDensity.exists_denominatorFree_blockSectionPolynomial
