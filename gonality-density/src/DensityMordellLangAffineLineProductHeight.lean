import DensityMordellLangAffineProductTheorem
import DensityMordellLangFiniteHeightComparison

/-! # The one-variable blocks give a height bound for at least one coordinate -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped ENNReal Polynomial

variable {k : Type*} [Field k] [NumberField k]

/-- At a zero of a polynomial in a single affine coordinate, the scalar
height is controlled by the coefficient height and the degree. -/
theorem affine_line_root_height {σ : Type*} [Unique σ] (Q : MvPolynomial σ k)
    (hQ : Q ≠ 0) (x : σ → k) (hx : MvPolynomial.aeval x Q = 0) :
    logHeight₁ (x default) ≤ Q.logHeight + (Module.finrank ℚ k : ℝ)*Q.totalDegree*Real.log 2 := by
  let e := uniqueAlgEquiv k σ
  let g := e Q
  have he : g.toMvPolynomial default = Q := e.symm_apply_apply Q
  have hroot : g.IsRoot (x default) := by
    have hh := DFunLike.congr_fun (MvPolynomial.eval_comp_toMvPolynomial x default) g
    change MvPolynomial.eval x (g.toMvPolynomial default) = g.eval (x default) at hh
    rw [he, ← MvPolynomial.aeval_eq_eval] at hh
    exact hh.symm.trans hx
  have hg : g ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hQ
  have hd : g.natDegree ≤ Q.totalDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [show g = uniqueAlgEquiv k σ Q from rfl, coeff_uniqueAlgEquiv]
    by_contra hn
    have hh := le_totalDegree (mem_support_iff.mpr hn)
    rw [Finsupp.sum_single_index (by simp)] at hh
    omega
  have hh : g.logHeight = Q.logHeight := by rw [← he, Polynomial.logHeight_toMvPolynomial]
  have hpos := (Polynomial.rootMultiplicity_pos hg).mpr hroot
  have hm : (1:ℝ) ≤ g.rootMultiplicity (x default) := by exact_mod_cast hpos
  calc logHeight₁ (x default) ≤ g.rootMultiplicity (x default) * logHeight₁ (x default) :=
         le_mul_of_one_le_left (by positivity) hm
       _ ≤ g.logHeight + (Module.finrank ℚ k : ℝ)*g.natDegree*Real.log 2 :=
         g.rootMultiplicity_mul_logHeight₁_le _
       _ ≤ _ := by rw [hh]; gcongr

/-- On a product of affine lines, a high index forces at least one point
coordinate to have bounded weighted height. The constants for the product
theorem are independent of the tuple and of the common tensor power. -/
theorem small_coordinate_of_affineProductEquation {m : ℕ} (w : Fin m → ℕ)
    (P : MvPolynomial (Fin m) k) (L : ℕ) (hL : ∀ i, w i ≤ L)
    (A : ℝ) (y : Fin m → k)
    (heq : HasAffineProductBlockEquation id w P L A y) :
    ∃ j, (w j : ℝ)*logHeight₁ (y j) ≤
      (A*(1+(Module.finrank ℚ k : ℝ)*Real.log 2))*(P.logHeight+L+1) := by
  classical
  obtain ⟨j,Q,hQ,hzero,_,hdeg,hht⟩ := heq
  let S := {i : Fin m // id i = j}
  let : Unique S := ⟨⟨⟨j,rfl⟩⟩, fun i ↦ Subtype.ext i.property⟩
  have h := affine_line_root_height Q hQ (fun i : S ↦ y i.val) hzero
  change logHeight₁ (y j) ≤ _ at h
  let d : ℝ := Module.finrank ℚ k
  let H := P.logHeight+L+1
  have hwH : (w j : ℝ) ≤ H := by
    have := P.logHeight_nonneg
    have h' : (w j : ℝ) ≤ L := by exact_mod_cast hL j
    dsimp [H]; linarith
  have hH : (0 : ℝ) ≤ H := (Nat.cast_nonneg _).trans hwH
  refine ⟨j,?_⟩
  calc (w j : ℝ)*logHeight₁ (y j) ≤ w j*(Q.logHeight+d*Q.totalDegree*Real.log 2) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
       _ = w j*Q.logHeight + (w j*d*Q.totalDegree*Real.log 2) := by ring
       _ ≤ A*H + (H*d*A*Real.log 2) := by gcongr
       _ = _ := by dsimp [H,d]; ring

/-- For a fixed finite projection to the affine line, the same small-coordinate
conclusion holds for the heights of the original rational points. It applies
to a product of affine curve charts with one prescribed finite projection.
The constants are independent of the rational points and of the weights. -/
theorem exists_weighted_point_height_bound_on_finite_line_chart
    {A : Type*} [CommRing A] [Algebra k A] [Algebra (MvPolynomial Unit k) A]
    [IsScalarTower k (MvPolynomial Unit k) A] [Module.Finite (MvPolynomial Unit k) A]
    {ι : Type*} [Fintype ι] (g : ι → A) (m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℕ, 1 ≤ C ∧ ∀ (a : Fin (m+1) → ℕ),
      (∀ j, 0 < a j) → (∀ j : Fin m, (C : ℝ) ≤ (a j.castSucc : ℝ)/a j.succ) →
      ∀ D : ℕ, 0 < D →
      let w := fun j : Fin (m+1) ↦ D*(a j.rev)^2
      ∀ L : ℕ, (∀ j, w j ≤ L) →
      ∀ (P : MvPolynomial (Fin (m+1)) k), P ≠ 0 → (∀ i, P.degreeOf i ≤ w i) →
      ∀ (p : Fin (m+1) → (A →ₐ[k] k)),
        let y := fun j ↦ p j (algebraMap (MvPolynomial Unit k) A (X ()))
        ((Nat.card (Fin (m+1)) + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ ≤
          weightedIndex w y (MvPolynomial.map (algebraMap k k) P) →
        ∃ j, (w j : ℝ)*affineGeneratorHeight g (p j) ≤ B*(P.logHeight+L+1) := by
  obtain ⟨A₀,hA,C,hC,hprod⟩ :=
    exists_affine_product_adjacent_ratio_constants (k := k) (τ := Fin (m+1)) θ hθ
  obtain ⟨b,t,hb,ht,hfin⟩ := exists_affineGeneratorHeight_le_of_finite
    (K := k) (X : Unit → MvPolynomial Unit k) adjoin_range_X g
  let d : ℝ := Module.finrank ℚ k
  let B₀ := A₀*(1+d*Real.log 2)
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀,d]; positivity
  refine ⟨b+t*B₀,by positivity,C,hC,?_⟩
  intro a ha hag D hD w L hL P hP hdeg p y hindex
  have heq : HasAffineProductBlockEquation id w P L A₀ y :=
    hprod id a ha hag D hD L hL P hP hdeg y hindex
  obtain ⟨j,hj⟩ := small_coordinate_of_affineProductEquation w P L hL A₀ y heq
  have hline := hfin (p j)
  have htgt : affineGeneratorHeight (X : Unit → MvPolynomial Unit k)
      ((p j).comp (IsScalarTower.toAlgHom k (MvPolynomial Unit k) A)) = logHeight₁ (y j) := by
    simp [affineGeneratorHeight, y]
  rw [htgt] at hline
  let H := P.logHeight+L+1
  have hwH : (w j : ℝ) ≤ H := by
    have := P.logHeight_nonneg
    have h' : (w j : ℝ) ≤ L := by exact_mod_cast hL j
    dsimp [H]; linarith
  refine ⟨j,?_⟩
  calc (w j : ℝ)*affineGeneratorHeight g (p j) ≤ w j*(b+t*logHeight₁ (y j)) :=
          mul_le_mul_of_nonneg_left hline (Nat.cast_nonneg _)
       _ = b*w j+t*(w j*logHeight₁ (y j)) := by ring
       _ ≤ b*H+t*(B₀*H) := add_le_add (mul_le_mul_of_nonneg_left hwH hb)
            (mul_le_mul_of_nonneg_left hj ht)
       _ = _ := by dsimp [H]; ring


end GonalityDensity

#print axioms GonalityDensity.small_coordinate_of_affineProductEquation

#print axioms GonalityDensity.exists_weighted_point_height_bound_on_finite_line_chart
