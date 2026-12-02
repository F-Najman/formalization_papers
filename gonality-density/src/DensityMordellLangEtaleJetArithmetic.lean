import DensityMordellLangEtaleFinitePlace
import DensityMordellLangEtaleInfinitePlace
import DensityMordellLangFirstWeightedJetHeight
import TauCeti.NumberTheory.Height.Affine
import Mathlib.NumberTheory.Height.NumberField

/-! # Global arithmetic bounds for actual étale Taylor coefficients -/

open Finset MvPolynomial Finsupp Height Height.AdmissibleAbsValues NumberField
open scoped ENNReal

namespace GonalityDensity

variable {F J : Type*} [Field F] [Finite J]

section Local

variable {I : Type*} [AdmissibleAbsValues F] [Finite I]

/-- Multiplying an archimedean constant and a power of an affine local
factor over all places gives the corresponding global height bound. -/
theorem logHeightAff_le_of_local_affineFactor_pow
    (x : I → F) (z : J → F) (C : ℝ) (hC : 1 ≤ C) (E : ℕ)
    (hArch : ∀ v ∈ archAbsVal (K := F), ∀ j,
      v (z j) ≤ C * max (⨆ i, v (x i)) 1 ^ E)
    (hFinite : ∀ v : nonarchAbsVal (K := F), ∀ j,
      v.val (z j) ≤ max (⨆ i, v.val (x i)) 1 ^ E) :
    logHeightAff z ≤ totalWeight F * Real.log C + E * logHeightAff x := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · rw [Subsingleton.elim z 0, logHeightAff_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hC))
      (mul_nonneg (Nat.cast_nonneg _) (logHeightAff_nonneg x))
  let L (v : AbsoluteValue F ℝ) (t : I → F) := max (⨆ i, v (t i)) 1
  let Z (v : AbsoluteValue F ℝ) := max (⨆ j, v (z j)) 1
  have hL (v) : 1 ≤ L v x := le_max_right _ _
  have hA (v) (hv : v ∈ archAbsVal (K := F)) : Z v ≤ C * L v x ^ E :=
    max_le (ciSup_le (hArch v hv))
      (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (hL v)))
  have hN (v : nonarchAbsVal (K := F)) : Z v.val ≤ L v.val x ^ E :=
    max_le (ciSup_le (hFinite v)) (one_le_pow₀ (hL v.val))
  have hAprod := Multiset.prod_map_le_prod_map₀ Z
    (fun v => C * L v x ^ E) (fun v _ => zero_le_one.trans (le_max_right _ _)) hA
  have hNprod := finprod_le_finprod₀ (hasFiniteMulSupport_max_iSup_nonarchAbsVal z)
    (fun v => zero_le_one.trans (le_max_right _ _))
    ((hasFiniteMulSupport_max_iSup_nonarchAbsVal x).pow E) hN
  change (∏ᶠ v : nonarchAbsVal (K := F), Z v.val) ≤
    ∏ᶠ v : nonarchAbsVal (K := F), L v.val x ^ E at hNprod
  rw [← finprod_pow (hasFiniteMulSupport_max_iSup_nonarchAbsVal x)] at hNprod
  have hAprod' :
      (Multiset.map Z (archAbsVal (K := F))).prod ≤
        C ^ totalWeight F * ((archAbsVal.map fun v => L v x).prod) ^ E := by
    refine hAprod.trans_eq ?_
    rw [Multiset.prod_map_mul, ← Multiset.prod_map_pow,
      show (fun _ : AbsoluteValue F ℝ => C) = Function.const _ C from rfl, Multiset.map_const,
      Multiset.prod_replicate]
    rfl
  have hM : mulHeightAff z ≤ C ^ totalWeight F * mulHeightAff x ^ E := by
    rw [mulHeightAff_eq z, mulHeightAff_eq x, mul_pow, ← mul_assoc]
    exact mul_le_mul hAprod' hNprod (finprod_nonneg fun _ => zero_le_one.trans (le_max_right _ _))
      (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (pow_nonneg
        (Multiset.prod_map_nonneg fun v _ => zero_le_one.trans (hL v)) _))
  have h := Real.log_le_log (mulHeightAff_pos z) hM
  rwa [Real.log_mul (pow_pos (zero_lt_one.trans_le hC) _).ne'
    (pow_pos (mulHeightAff_pos x) _).ne', Real.log_pow, Real.log_pow,
    ← logHeightAff_eq_log_mulHeightAff, ← logHeightAff_eq_log_mulHeightAff] at h

end Local

section Etale

variable {k σ A : Type*} [Field k] [NumberField F] [Algebra k F] [Fintype σ]
  [CommRing A] [Algebra k A] [Algebra (MvPolynomial σ k) A]
  [IsScalarTower k (MvPolynomial σ k) A]

/-- The arithmetic data used by the implicit Taylor estimates: the centers,
the nonzero coefficients of the relations, and the inverse implicit derivatives. -/
noncomputable def etaleJetHeightInput
    (φ : A →ₐ[k] F) (y : J → A) (P : J → MvPolynomial (Option σ) k) :
    ((J ⊕ σ) ⊕ ((Σ j : J, (P j).support) ⊕ J)) → F :=
  Sum.elim (Sum.elim (φ ∘ y) (φ ∘ etaleCoordinate (k := k)))
    (Sum.elim (fun q => algebraMap k F ((P q.1).coeff q.2))
      (fun j => (φ (aeval (fun i => i.elim (y j) (etaleCoordinate (k := k)))
        (pderiv none (P j))))⁻¹))

variable [Algebra.FormallyEtale (MvPolynomial σ k) A]

set_option backward.isDefEq.respectTransparency false in
/-- Local bounds for actual Taylor coefficients with one common maximum
for the input data of a fixed family of implicit equations. -/
theorem abv_etaleFormalExpansion_coefficients_le
    (φ : A →ₐ[k] F) (τ : A →ₐ[k] MvPowerSeries σ F)
    (hτ₀ : ∀ a, MvPowerSeries.constantCoeff (τ a) = φ a)
    (hτX : ∀ i : σ, τ (etaleCoordinate (k := k) i) =
      MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i)
    (y : J → A) (P : J → MvPolynomial (Option σ) k)
    (hP : ∀ j, aeval (fun i => i.elim (y j) (etaleCoordinate (k := k))) (P j) = 0)
    (hR : ∀ j, φ (aeval (fun i => i.elim (y j) (etaleCoordinate (k := k)))
      (pderiv none (P j))) ≠ 0)
    (D S : ℕ) (hD : ∀ j, (P j).totalDegree ≤ D) (hS : ∀ j, (P j).support.card ≤ S)
    (d : σ →₀ ℕ) (hd : d ≠ 0) :
    let E := 2 * d.degree - 1
    let C := max 1 ((D : ℝ) * (8 * (D : ℝ) ^ 3) ^ (d.degree - 1) *
      (Fintype.card σ : ℝ) ^ d.degree * (S : ℝ) ^ E)
    let L (v : AbsoluteValue F ℝ) := max (⨆ i, v (etaleJetHeightInput φ y P i)) 1
    (∀ v ∈ archAbsVal (K := F), ∀ j,
      v (MvPowerSeries.coeff d (τ (y j))) ≤ C * L v ^ (E * (D + 2))) ∧
    (∀ v : nonarchAbsVal (K := F), ∀ j,
      v.val (MvPowerSeries.coeff d (τ (y j))) ≤ L v.val ^ (E * (D + 2))) := by
  classical
  intro E C L₀
  let R (j : J) := φ (aeval (fun i => i.elim (y j) (etaleCoordinate (k := k)))
    (pderiv none (P j)))
  let x := etaleJetHeightInput φ y P
  let M (v : AbsoluteValue F ℝ) := max (⨆ i, v (x i)) 1
  have hM v : 1 ≤ M v := le_max_right _ _
  have hx (v : AbsoluteValue F ℝ) (i : ((J ⊕ σ) ⊕ ((Σ j : J, (P j).support) ⊕ J))) :
      v (x i) ≤ M v :=
    (le_ciSup (Finite.bddAbove_range (fun j => v (x j))) i).trans (le_max_left _ _)
  have hy (v : AbsoluteValue F ℝ) (j : J) : v (φ (y j)) ≤ M v := hx v (.inl (.inl j))
  have hX (v : AbsoluteValue F ℝ) (i : σ) :
      v (φ (etaleCoordinate (k := k) i)) ≤ M v := hx v (.inl (.inr i))
  have hInv (v : AbsoluteValue F ℝ) (j : J) : (v (R j))⁻¹ ≤ M v := by
    rw [← map_inv₀]
    exact hx v (.inr (.inr j))
  have hCoeff (v : AbsoluteValue F ℝ) (j : J) (a : Option σ →₀ ℕ) :
      v (algebraMap k F ((P j).coeff a)) ≤ M v := by
    by_cases h : a ∈ (P j).support
    · exact hx v (.inr (.inl ⟨j, ⟨a, h⟩⟩))
    · rw [MvPolynomial.notMem_support_iff.mp h, map_zero, map_zero]
      exact zero_le_one.trans (hM v)
  have hPow (v : AbsoluteValue F ℝ) (n : ℕ) (hn : n ≤ D) :
      M v * M v ^ n * M v ≤ M v ^ (D + 2) := by
    calc
      _ ≤ M v * M v ^ D * M v := by
        have h0 := zero_le_one.trans (hM v)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hM v) hn) h0) h0
      _ = _ := by rw [pow_add, pow_two]; ring
  constructor
  · intro v hv j
    have hvNat (n : ℕ) : v (n : F) = n := by
      let place : NumberField.InfinitePlace F := ⟨v, NumberField.mem_multisetInfinitePlace.mp hv⟩
      exact place.map_natCast n
    have h := abv_etaleFormalExpansion_coefficient_le_of_radius
      φ τ hτ₀ hτX v hvNat (M v) (hM v) (y j) (P j)
      (hX v) (hy v j) (hR j) (hP j) d hd
    let L := polynomialLength (pullbackAbsoluteValue v (algebraMap k F)) (P j)
    have hLen : L ≤ (S : ℝ) * M v := by
      unfold L polynomialLength
      calc
        _ ≤ ∑ _ ∈ (P j).support, M v := Finset.sum_le_sum (fun a _ => hCoeff v j a)
        _ = ((P j).support.card : ℝ) * M v := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS j) (zero_le_one.trans (hM v))
    have hLoc : L * M v ^ (P j).totalDegree / v (R j) ≤ (S : ℝ) * M v ^ (D + 2) := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ ((S : ℝ) * M v) * M v ^ (P j).totalDegree * M v := by
          have h0 := zero_le_one.trans (hM v)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hLen (pow_nonneg h0 _)) (hInv v j)
            (inv_nonneg.mpr (v.nonneg _))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h0) (pow_nonneg h0 _))
        _ = (S : ℝ) * (M v * M v ^ (P j).totalDegree * M v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hPow v _ (hD j)) (Nat.cast_nonneg _)
    change v (MvPowerSeries.coeff d (τ (y j))) ≤ C * M v ^ (E * (D + 2))
    refine h.trans ?_
    have h0 : 0 ≤ L * M v ^ (P j).totalDegree / v (R j) :=
      div_nonneg (mul_nonneg (polynomialLength_nonneg _ _) (pow_nonneg (zero_le_one.trans (hM v)) _))
        (v.nonneg _)
    have hDD : ((P j).totalDegree : ℝ) ≤ D := by exact_mod_cast hD j
    calc
      _ ≤ (D : ℝ) * (8 * (D : ℝ) ^ 3) ^ (d.degree - 1) *
          ((S : ℝ) * M v ^ (D + 2)) ^ E * (Fintype.card σ : ℝ) ^ d.degree := by
        change ((P j).totalDegree : ℝ) * (8 * ((P j).totalDegree : ℝ) ^ 3) ^ (d.degree - 1) *
          (L * M v ^ (P j).totalDegree / v (R j)) ^ E * _ ≤ _
        gcongr
      _ ≤ _ := by
        rw [mul_pow (S : ℝ), Nat.mul_comm E, pow_mul]
        calc
          _ = ((D : ℝ) * (8 * (D : ℝ) ^ 3) ^ (d.degree - 1) *
              (Fintype.card σ : ℝ) ^ d.degree * (S : ℝ) ^ E) *
              (M v ^ (D + 2)) ^ E := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pow_nonneg (pow_nonneg (zero_le_one.trans (hM v)) _) _)
  · intro v j
    have hv : IsNonarchimedean (v.val : F → ℝ) :=
      Height.AdmissibleAbsValues.isNonarchimedean _ v.property
    have h := abv_etaleFormalExpansion_coefficient_le_nonarchimedean_of_radius
      φ v.val hv τ hτ₀ hτX (M v.val) (hM _) (y j) (P j)
      (hX _) (hy _ _) (hR _) (hP _) (M v.val) (hCoeff _ _) d hd
    change v.val (MvPowerSeries.coeff d (τ (y j))) ≤ M v.val ^ (E * (D + 2))
    have hLoc : M v.val * M v.val ^ (P j).totalDegree / v.val (R j) ≤
        M v.val ^ (D + 2) := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (hInv v.val j) (by positivity)).trans
        (hPow _ _ (hD j))
    refine h.trans ?_
    rw [Nat.mul_comm E, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hLoc E

set_option backward.isDefEq.respectTransparency false in
/-- Uniform global bound for the actual Taylor coefficients of a finite family
of functions on an étale chart. -/
theorem logHeightAff_etaleFormalExpansion_coefficients_le
    (φ : A →ₐ[k] F) (τ : A →ₐ[k] MvPowerSeries σ F)
    (hτ₀ : ∀ a, MvPowerSeries.constantCoeff (τ a) = φ a)
    (hτX : ∀ i : σ, τ (etaleCoordinate (k := k) i) =
      MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i)
    (y : J → A) (P : J → MvPolynomial (Option σ) k)
    (hP : ∀ j, aeval (fun i => i.elim (y j) (etaleCoordinate (k := k))) (P j) = 0)
    (hR : ∀ j, φ (aeval (fun i => i.elim (y j) (etaleCoordinate (k := k)))
      (pderiv none (P j))) ≠ 0)
    (D S : ℕ) (hD : ∀ j, (P j).totalDegree ≤ D) (hS : ∀ j, (P j).support.card ≤ S)
    (d : σ →₀ ℕ) (hd : d ≠ 0) :
    let E := 2 * d.degree - 1
    let C := max 1 ((D : ℝ) * (8 * (D : ℝ) ^ 3) ^ (d.degree - 1) *
      (Fintype.card σ : ℝ) ^ d.degree * (S : ℝ) ^ E)
    logHeightAff (fun j => MvPowerSeries.coeff d (τ (y j))) ≤
      totalWeight F * Real.log C +
        (E * (D + 2) : ℕ) * logHeightAff (etaleJetHeightInput φ y P) := by
  intro E C
  obtain ⟨hArch, hFinite⟩ :=
    abv_etaleFormalExpansion_coefficients_le φ τ hτ₀ hτX y P hP hR D S hD hS d hd
  exact logHeightAff_le_of_local_affineFactor_pow _ _ C (le_max_left _ _)
    (E * (D + 2)) hArch hFinite

/-- The arithmetic jet bound at order zero is the height of the input tuple.
Positive orders also have the explicit archimedean counting term. -/
noncomputable def etaleJetCoefficientHeightBound
    (F : Type*) [Field F] [NumberField F] (D S N q : ℕ) (H : ℝ) : ℝ :=
  if q = 0 then H else
    let E := 2 * q - 1
    let C := max 1 ((D : ℝ) * (8 * (D : ℝ) ^ 3) ^ (q - 1) * (N : ℝ) ^ q * (S : ℝ) ^ E)
    totalWeight F * Real.log C + (E * (D + 2) : ℕ) * H

set_option backward.isDefEq.respectTransparency false in
/-- A projective frame height exceeding the explicit arithmetic bounds on
every jet below the threshold forces all of those jets of the section to
vanish. The numerator functions are expanded on the same formal chart. -/
theorem mem_weightedJetIdeal_of_etale_frame_height_gap
    (φ : A →ₐ[k] F) (τ : A →ₐ[k] MvPowerSeries σ F)
    (hτ₀ : ∀ a, MvPowerSeries.constantCoeff (τ a) = φ a)
    (hτX : ∀ i : σ, τ (etaleCoordinate (k := k) i) =
      MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i)
    (y : J → A) (P : J → MvPolynomial (Option σ) k)
    (hP : ∀ j, aeval (fun i => i.elim (y j) (etaleCoordinate (k := k))) (P j) = 0)
    (hR : ∀ j, φ (aeval (fun i => i.elim (y j) (etaleCoordinate (k := k)))
      (pderiv none (P j))) ≠ 0)
    (D S : ℕ) (hD : ∀ j, (P j).totalDegree ≤ D) (hS : ∀ j, (P j).support.card ≤ S)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ)
    (f : MvPowerSeries σ F) (g : J → MvPowerSeries σ F)
    (hframes : ∀ j, g j * f = τ (y j))
    (hgap : ∀ d : σ →₀ ℕ, d.weight w < n →
      etaleJetCoefficientHeightBound F D S (Fintype.card σ) d.degree
        (logHeightAff (etaleJetHeightInput φ y P)) <
      Height.logHeight (fun j => MvPowerSeries.constantCoeff (g j))) :
    f ∈ weightedJetIdeal (fun i => (w i : ℝ≥0∞)) n := by
  refine mem_weightedJetIdeal_of_frame_height_gap w hw n f g fun d hd => ?_
  simp only [hframes]
  refine ((logHeight_le_logHeightAff _).trans ?_).trans_lt (hgap d hd)
  by_cases h0 : d = 0
  · subst d
    simp only [MvPowerSeries.coeff_zero_eq_constantCoeff, hτ₀, map_zero,
      etaleJetCoefficientHeightBound, ite_eq_left]
    exact Height.logHeightAff_comp_le (fun j : J => Sum.inl (Sum.inl j))
      (etaleJetHeightInput φ y P)
  · have hDeg : d.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff d).mp h)
    simpa only [etaleJetCoefficientHeightBound, ite_eq_right hDeg] using
      logHeightAff_etaleFormalExpansion_coefficients_le φ τ hτ₀ hτX y P hP hR D S hD hS d h0

omit [Fintype σ] [Finite J] [NumberField F] [Algebra k F] [Algebra k A]
  [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
  [Algebra.FormallyEtale (MvPolynomial σ k) A] [CommRing A] [Field k] in
theorem etaleJetCoefficientHeightBound_mono [NumberField F]
    (D S N : ℕ) (hD : 0 < D) (hS : 0 < S) (hN : 0 < N)
    (H : ℝ) (hH : 0 ≤ H) :
    Monotone (fun q => etaleJetCoefficientHeightBound F D S N q H) := by
  intro q q' hqq
  have hD₁ : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hS₁ : 1 ≤ (S : ℝ) := by exact_mod_cast hS
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hB : 1 ≤ 8 * (D : ℝ) ^ 3 := by
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hD₁)
  simp only [etaleJetCoefficientHeightBound]
  by_cases hq' : q' = 0
  · have hq : q = 0 := Nat.eq_zero_of_le_zero (hq' ▸ hqq)
    simp [hq, hq']
  rw [ite_eq_right hq']
  by_cases hq : q = 0
  · rw [ite_eq_left hq]
    have hn : 1 ≤ (2 * q' - 1) * (D + 2) := by
      exact Nat.mul_pos (by omega) (by omega)
    have h := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (((2 * q' - 1) * (D + 2) : ℕ) : ℝ) by exact_mod_cast hn) hH
    have hconst : 0 ≤ (totalWeight F : ℝ) *
        Real.log (max 1 ((D : ℝ) * (8 * (D : ℝ) ^ 3) ^ (q' - 1) *
          (N : ℝ) ^ q' * (S : ℝ) ^ (2 * q' - 1))) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
    simpa only [one_mul] using le_trans h (le_add_of_nonneg_left hconst)
  rw [ite_eq_right hq]
  have hE : 2 * q - 1 ≤ 2 * q' - 1 := by omega
  have hq₁ : q - 1 ≤ q' - 1 := by omega
  have hC :
      (D : ℝ) * (8 * (D : ℝ) ^ 3) ^ (q - 1) * (N : ℝ) ^ q * (S : ℝ) ^ (2 * q - 1) ≤
      (D : ℝ) * (8 * (D : ℝ) ^ 3) ^ (q' - 1) * (N : ℝ) ^ q' * (S : ℝ) ^ (2 * q' - 1) := by
    have h1 := pow_le_pow_right₀ hB hq₁
    have h2 := pow_le_pow_right₀ hN₁ hqq
    have h3 := pow_le_pow_right₀ hS₁ hE
    gcongr
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le_max le_rfl hC)) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right (D + 2) hE) hH)

set_option backward.isDefEq.respectTransparency false in
/-- A single height threshold, depending on the input heights and the
jet-order cap, forces weighted vanishing of the framed section. -/
theorem mem_weightedJetIdeal_of_etale_frame_height_threshold
    (φ : A →ₐ[k] F) (τ : A →ₐ[k] MvPowerSeries σ F)
    (hτ₀ : ∀ a, MvPowerSeries.constantCoeff (τ a) = φ a)
    (hτX : ∀ i : σ, τ (etaleCoordinate (k := k) i) =
      MvPowerSeries.C (φ (etaleCoordinate (k := k) i)) + MvPowerSeries.X i)
    (y : J → A) (P : J → MvPolynomial (Option σ) k)
    (hP : ∀ j, aeval (fun i => i.elim (y j) (etaleCoordinate (k := k))) (P j) = 0)
    (hR : ∀ j, φ (aeval (fun i => i.elim (y j) (etaleCoordinate (k := k)))
      (pderiv none (P j))) ≠ 0)
    (D S : ℕ) (hD₁ : 0 < D) (hS₁ : 0 < S) (hσ : 0 < Fintype.card σ)
    (hD : ∀ j, (P j).totalDegree ≤ D) (hS : ∀ j, (P j).support.card ≤ S)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ)
    (f : MvPowerSeries σ F) (g : J → MvPowerSeries σ F)
    (hframes : ∀ j, g j * f = τ (y j))
    (hgap : etaleJetCoefficientHeightBound F D S (Fintype.card σ) n
        (logHeightAff (etaleJetHeightInput φ y P)) <
      Height.logHeight (fun j => MvPowerSeries.constantCoeff (g j))) :
    f ∈ weightedJetIdeal (fun i => (w i : ℝ≥0∞)) n := by
  refine mem_weightedJetIdeal_of_etale_frame_height_gap
    φ τ hτ₀ hτX y P hP hR D S hD hS w hw n f g hframes fun d hd => ?_
  have hdegree : d.degree ≤ d.weight w := by
    rw [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [nsmul_eq_mul]
      exact Nat.le_mul_of_pos_right _ (hw i)
  exact (etaleJetCoefficientHeightBound_mono D S (Fintype.card σ) hD₁ hS₁ hσ _
    (logHeightAff_nonneg _) (hdegree.trans hd.le)).trans_lt hgap

end Etale

end GonalityDensity

#print axioms GonalityDensity.logHeightAff_le_of_local_affineFactor_pow
#print axioms GonalityDensity.logHeightAff_etaleFormalExpansion_coefficients_le
#print axioms GonalityDensity.mem_weightedJetIdeal_of_etale_frame_height_gap
#print axioms GonalityDensity.mem_weightedJetIdeal_of_etale_frame_height_threshold
