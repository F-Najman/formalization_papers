import X1191.PrimeEulerProducts
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-! Taylor expansions of reduced Siegel products in the parameter at the wide cusp. -/

open Filter Finset TauCeti PowerSeries
open scoped Topology PowerSeries.WithPiTopology

namespace X1191.PrimeEulerTaylor
noncomputable section

/-- Half of an Euler product at an odd level 2h+1. -/
def half (h : ℕ) (k : ℕ) (z : ℂ) := ∏' n : ℕ, (1 - z ^ ((2*h+1)*n+k))
def factorAt (h k : ℕ) (z : ℂ) := half h k z * half h (2*h+1-k) z
def reduced (h : ℕ) (a : Fin h → ℤ) (z : ℂ) := ∏ i, factorAt h (i.val+1) z ^ a i

variable (hsize : ℕ)

private abbrev disc : Set ℂ := Metric.ball 0 1
private theorem zero_mem_disc : (0 : ℂ) ∈ disc := Metric.mem_ball_self zero_lt_one

private def trunc (k N : ℕ) (z : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, (1 - z ^ ((2*hsize+1) * n + k))

set_option maxRecDepth 4096 in
private theorem hasProd_half_uniform (k : ℕ) :
    HasProdLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ 1 - z ^ ((2*hsize+1)*n+k)) (half hsize k) disc := by
  unfold half
  simp_rw [sub_eq_add_neg]
  refine hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball fun S hS hcomp ↦ ?_
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ z ∈ S, ‖z‖ ≤ ρ := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    obtain ⟨z, hz, hm⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖z‖, norm_nonneg z, by simpa [Metric.mem_ball] using hS hz, hm⟩
  have hr : ρ ^ ((2*hsize+1) : ℕ) < 1 := pow_lt_one₀ hρ₀ hρ₁ (by omega)
  refine ((summable_geometric_of_lt_one (pow_nonneg hρ₀ _) hr).mul_left
    (ρ ^ k)).hasProdUniformlyOn_nat_one_add hcomp (.of_forall fun n z hz ↦ ?_)
      fun n ↦ by fun_prop
  calc ‖-(z ^ ((2*hsize+1)*n+k))‖ = ‖z‖ ^ ((2*hsize+1)*n+k) := by rw [norm_neg, norm_pow]
    _ ≤ ρ ^ ((2*hsize+1)*n+k) := pow_le_pow_left₀ (norm_nonneg _) (hρ z hz) _
    _ = ρ ^ k * (ρ ^ ((2*hsize+1) : ℕ)) ^ n := by rw [pow_add, pow_mul, mul_comm]

private theorem trunc_diff (k N : ℕ) : Differentiable ℂ (trunc hsize k N) := by
  unfold trunc
  exact Differentiable.fun_finsetProd fun i _ ↦ by fun_prop

private theorem tendsto_trunc (k : ℕ) :
    TendstoLocallyUniformlyOn (trunc hsize k) (half hsize k) atTop disc :=
  (hasProd_half_uniform hsize k).tendstoLocallyUniformlyOn_finsetRange

theorem analyticAt_half (k : ℕ) : AnalyticAt ℂ (half hsize k) 0 :=
  ((tendsto_trunc hsize k).differentiableOn
    (Eventually.of_forall fun N ↦ (trunc_diff hsize k N).differentiableOn)
    Metric.isOpen_ball).analyticAt (Metric.isOpen_ball.mem_nhds zero_mem_disc)

theorem half_zero {k : ℕ} (hk : 0 < k) : half hsize k 0 = 1 := by
  have hn (n : ℕ) : (2*hsize+1)*n+k ≠ 0 := by omega
  simp [half, zero_pow (hn _)]

theorem factorAt_zero {k : ℕ} (hk : 0 < k) (hk' : k < (2*hsize+1)) : factorAt hsize k 0 = 1 := by
  rw [factorAt, half_zero hsize hk, half_zero hsize (by omega : 0 < (2*hsize+1)-k), mul_one]

theorem analyticAt_factorAt (k : ℕ) : AnalyticAt ℂ (factorAt hsize k) 0 :=
  (analyticAt_half hsize k).mul (analyticAt_half hsize ((2*hsize+1)-k))

private theorem analyticAt_trunc (k N : ℕ) : AnalyticAt ℂ (trunc hsize k N) 0 :=
  (trunc_diff hsize k N).analyticAt 0

private theorem analyticAt_finsetProd {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, f i z) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) 0)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem taylorSeries_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    taylorSeries (fun z ↦ ∏ i ∈ s, f i z) 0 = ∏ i ∈ s, taylorSeries (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorSeries_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hs : ∀ i ∈ s, AnalyticAt ℂ (f i) 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [← ih hs]
    exact taylorSeries_mul (hf a (Finset.mem_insert_self _ _))
      (analyticAt_finsetProd s f hs)

private theorem taylorSeries_one_sub_pow (d : ℕ) :
    taylorSeries (fun z : ℂ ↦ 1 - z ^ d) 0 = 1 - X ^ d := by
  rw [show (fun z : ℂ ↦ 1 - z ^ d) = (fun _ : ℂ ↦ 1) - (fun z ↦ z) ^ d by rfl,
    taylorSeries_sub analyticAt_const (analyticAt_id.pow d), taylorSeries_const,
    map_one, taylorSeries_pow analyticAt_id, taylorSeries_id]

private theorem taylorSeries_trunc (k N : ℕ) :
    taylorSeries (trunc hsize k N) 0 = ∏ n ∈ Finset.range N, (1 - X ^ ((2*hsize+1)*n+k)) := by
  unfold trunc
  rw [taylorSeries_prod _ _ (fun n _ ↦ by fun_prop)]
  exact Finset.prod_congr rfl fun n _ ↦ taylorSeries_one_sub_pow _

private theorem tendsto_coeff_trunc (k d : ℕ) :
    Tendsto (fun N ↦ coeff d (taylorSeries (trunc hsize k N) 0))
      atTop (𝓝 (coeff d (taylorSeries (half hsize k) 0))) := by
  have h := ((tendsto_trunc hsize k).iteratedDeriv
    (Eventually.of_forall fun N ↦ (trunc_diff hsize k N).differentiableOn)
      Metric.isOpen_ball d).tendsto_at zero_mem_disc
  simp_rw [← (analyticAt_trunc hsize k _).factorial_smul_coeff_taylorSeries d,
    ← (analyticAt_half hsize k).factorial_smul_coeff_taylorSeries d, nsmul_eq_mul] at h
  have hne : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simpa [hne, ← mul_assoc] using h.const_mul (d.factorial : ℂ)⁻¹

private theorem hasProd_taylorSeries_half (k : ℕ) :
    HasProd (fun n : ℕ ↦ 1 - (X : PowerSeries ℂ) ^ ((2*hsize+1)*n+k)) (taylorSeries (half hsize k) 0) := by
  let F := fun N : ℕ ↦ Finset.range (N+1)
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (R := ℂ)
    (g := fun n : ℕ ↦ 1 - (X : PowerSeries ℂ) ^ ((2*hsize+1)*n+k)) F (by
      intro N n hn
      have hn' : N+1 ≤ n := Nat.le_of_not_gt (by simpa [F] using hn)
      rw [sub_sub_cancel_left, dvd_neg]
      exact pow_dvd_pow _ (by nlinarith))
  convert hp using 1
  ext d
  have htrunc := tendsto_coeff_trunc hsize k d
  simp_rw [taylorSeries_trunc] at htrunc
  have hp' := (WithPiTopology.tendsto_iff_coeff_tendsto ℂ _ _ _).mp
    ((Tendsto.comp hp Filter.tendsto_finset_range) : Tendsto _ atTop _) d
  exact tendsto_nhds_unique htrunc hp'

private def formalUnit (R : Type*) [CommRing R] (r : ℕ+) : (PowerSeries R)ˣ :=
  Units.map (PowerSeries.expand r r.ne_zero).toMonoidHom ((invOneSubPow R 1)⁻¹)

private theorem formalUnit_zpow (R : Type*) [CommRing R] (r : ℕ+) (a : ℤ) :
    (↑(formalUnit R r ^ a) : PowerSeries R) =
      expand r r.ne_zero ↑(invOneSubPow R 1 ^ (-a)) := by
  rw [formalUnit, ← map_zpow, inv_zpow, ← zpow_neg]
  rfl

private theorem formalUnit_val (R : Type*) [CommRing R] (r : ℕ+) :
    (formalUnit R r : PowerSeries R) = 1 - X ^ (r : ℕ) := by
  unfold formalUnit
  rw [Units.coe_map]
  change expand r r.ne_zero (invOneSubPow R 1).inv = _
  rw [invOneSubPow_inv_eq_one_sub_pow, pow_one, map_sub, map_one, expand_X]

private def degreePNat (k : ℕ) (hk : 0 < k) (j : ℕ) : ℕ+ := ⟨(2*hsize+1)*j+k, by omega⟩

private theorem mul_hasProd_unit_zpow {ι : Type*} (u : ι → (PowerSeries ℂ)ˣ)
    (v : (PowerSeries ℂ)ˣ) (a : ℤ)
    (h1 : HasProd (fun i ↦ (u i : PowerSeries ℂ)) (v : PowerSeries ℂ))
    (hm : Multipliable (fun i ↦ (↑(u i ^ a) : PowerSeries ℂ))) :
    HasProd (fun i ↦ (↑(u i ^ a) : PowerSeries ℂ)) (↑(v ^ a) : PowerSeries ℂ) := by
  cases a with
  | ofNat n =>
    change HasProd (fun i ↦ (↑(u i ^ (n : ℤ)) : PowerSeries ℂ))
      (↑(v ^ (n : ℤ)) : PowerSeries ℂ)
    simpa only [zpow_natCast, Units.val_pow_eq_pow_val] using h1.pow n
  | negSucc n =>
    have hpos : HasProd (fun i ↦ (↑(u i ^ (n+1)) : PowerSeries ℂ))
        (↑(v ^ (n+1)) : PowerSeries ℂ) := by
      simpa only [Units.val_pow_eq_pow_val] using h1.pow (n+1)
    have hm1 : HasProd (fun i ↦ (↑(u i ^ (n+1)) : PowerSeries ℂ) *
        ↑(u i ^ Int.negSucc n)) 1 := by
      apply hasProd_one.congr_fun
      intro i
      rw [zpow_negSucc, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have he := (hpos.mul hm.hasProd).unique hm1
    rw [zpow_negSucc]
    convert hm.hasProd using 1
    symm
    calc
      _ = (↑((v ^ (n+1))⁻¹) : PowerSeries ℂ) *
          ((↑(v ^ (n+1)) : PowerSeries ℂ) * ∏' i, (↑(u i ^ Int.negSucc n) : PowerSeries ℂ)) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = _ := by rw [he, mul_one]

private theorem taylorSeries_zpow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 ≠ 0)
    (u : (PowerSeries ℂ)ˣ) (hu : taylorSeries f 0 = u) (a : ℤ) :
    taylorSeries (fun z ↦ f z ^ a) 0 = ↑(u ^ a) := by
  cases a with
  | ofNat n =>
    change taylorSeries (fun z ↦ f z ^ (n : ℤ)) 0 = ↑(u ^ (n : ℤ))
    simp only [zpow_natCast, Units.val_pow_eq_pow_val]
    change taylorSeries (f ^ n) 0 = _
    rw [taylorSeries_pow hf, hu]
  | negSucc n =>
    simp only [zpow_negSucc]
    change taylorSeries ((f ^ (n+1))⁻¹) 0 = _
    rw [taylorSeries_inv (hf.pow _) (pow_ne_zero _ h0), taylorSeries_pow hf, hu]
    rw [← Units.val_pow_eq_pow_val]
    exact (PowerSeries.eq_inv_iff_mul_eq_one (by
      exact (isUnit_iff_constantCoeff.mp ((u ^ (n+1)).isUnit)).ne_zero)).mpr (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) |>.symm

private def halfUnit (k : ℕ) (hk : 0 < k) : (PowerSeries ℂ)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_taylorSeries (f := half hsize k) (a := 0), half_zero hsize hk]; exact isUnit_one)).unit

private theorem halfUnit_val (k : ℕ) (hk : 0 < k) :
    (halfUnit hsize k hk : PowerSeries ℂ) = taylorSeries (half hsize k) 0 :=
  (IsUnit.unit_spec _)

private theorem hasProd_half_zpow (k : ℕ) (hk : 0 < k) (a : ℤ) :
    HasProd (fun j : ℕ ↦ (↑(formalUnit ℂ (degreePNat hsize k hk j) ^ a) : PowerSeries ℂ))
      (↑(halfUnit hsize k hk ^ a) : PowerSeries ℂ) := by
  apply mul_hasProd_unit_zpow
  · rw [halfUnit_val]
    apply (hasProd_taylorSeries_half hsize k).congr_fun
    intro j
    rw [formalUnit_val]
    rfl
  · refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun N ↦ Finset.range (N+1)) ?_).multipliable
    intro N j hj
    rw [formalUnit_zpow]
    have hnj : N+1 ≤ j := Nat.le_of_not_gt (by simpa using hj)
    exact (pow_dvd_pow _ (by change N+1 ≤ (2*hsize+1)*j+k; nlinarith)).trans
      (X_pow_dvd_expand_invOneSubPow_zpow_sub_one _ _ _)

private def label (i : Fin hsize) (b : Bool) : ℕ :=
  if b then i.val+1 else (2*hsize+1)-(i.val+1)

private theorem label_pos (i : Fin hsize) (b : Bool) : 0 < label hsize i b := by
  have := i.isLt
  cases b <;> simp [label]
  omega

private theorem label_lt (i : Fin hsize) (b : Bool) : label hsize i b < (2*hsize+1) := by
  have := i.isLt
  cases b <;> simp [label]
  omega

private def degreeIndex (p : (Fin hsize × Bool) × ℕ) : ℕ+ :=
  degreePNat hsize (label hsize p.1.1 p.1.2) (label_pos hsize _ _) p.2

private theorem degreeIndex_residue (p : (Fin hsize × Bool) × ℕ) :
    (degreeIndex hsize p : ℕ) % (2*hsize+1) = label hsize p.1.1 p.1.2 := by
  change ((2*hsize+1)*p.2 + label hsize p.1.1 p.1.2) % (2*hsize+1) = _
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (label_lt hsize _ _)]

private theorem degreeIndex_injective : Function.Injective (degreeIndex hsize) := by
  rintro ⟨⟨i,b⟩,j⟩ ⟨⟨i',b'⟩,j'⟩ h
  have hi := i.isLt
  have hi' := i'.isLt
  have hr := (degreeIndex_residue hsize ((i,b),j)).symm.trans
    ((congrArg (fun r : ℕ+ ↦ (r : ℕ) % (2*hsize+1)) h).trans (degreeIndex_residue hsize ((i',b'),j')))
  change label hsize i b = label hsize i' b' at hr
  have hj := congrArg (fun r : ℕ+ ↦ (r : ℕ)) h
  change (2*hsize+1)*j + label hsize i b = (2*hsize+1)*j' + label hsize i' b' at hj
  have hj' : j = j' := by
    rw [hr] at hj
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*hsize+1) (Nat.add_right_cancel hj)
  have hpair : (i,b) = (i',b') := by
    cases b <;> cases b' <;> simp [label] at hr ⊢
    all_goals omega
  rw [hpair, hj']

private theorem degreeIndex_mem_range (r : ℕ+) (hr : (r : ℕ) % (2*hsize+1) ≠ 0) :
    r ∈ Set.range (degreeIndex hsize) := by
  have hlt : (r : ℕ) % (2*hsize+1) < (2*hsize+1) := Nat.mod_lt _ (by omega)
  have he : (2*hsize+1) * ((r : ℕ) / (2*hsize+1)) + ((r : ℕ) % (2*hsize+1)) = (r : ℕ) := by
    simpa [Nat.add_comm] using (Nat.mod_add_div (r : ℕ) (2*hsize+1))
  by_cases h : (r : ℕ) % (2*hsize+1) ≤ hsize
  · let i : Fin hsize := ⟨(r : ℕ) % (2*hsize+1) - 1, by omega⟩
    refine ⟨((i,true), (r : ℕ)/(2*hsize+1)), PNat.eq ?_⟩
    change (2*hsize+1)*((r : ℕ)/(2*hsize+1)) + label hsize i true = _
    simp [label, i]
    omega
  · let i : Fin hsize := ⟨(2*hsize) - (r : ℕ) % (2*hsize+1), by omega⟩
    refine ⟨((i,false), (r : ℕ)/(2*hsize+1)), PNat.eq ?_⟩
    change (2*hsize+1)*((r : ℕ)/(2*hsize+1)) + label hsize i false = _
    simp [label, i]
    omega

open PrimeEulerProducts in
private theorem weight_degreeIndex (a : Fin hsize → ℤ) (p : (Fin hsize × Bool) × ℕ) :
    siegelWeight hsize a (degreeIndex hsize p : ℕ) = a p.1.1 := by
  simp only [siegelWeight, degreeIndex_residue]
  obtain ⟨⟨i,b⟩,j⟩ := p
  have hi := i.isLt
  cases b
  · have h : ¬(0 < label hsize i false ∧ label hsize i false ≤ hsize) := by simp [label]; omega
    have h' : hsize < label hsize i false := by simp [label]; omega
    dsimp only
    rw [dite_eq_right h, dite_eq_left h']
    congr 1
    exact Fin.ext (by simp [label]; omega)
  · have h : 0 < label hsize i true ∧ label hsize i true ≤ hsize := by simp [label]
    dsimp only
    rw [dite_eq_left h]
    congr 1

private theorem continuous_castSeries : Continuous (PowerSeries.map (Int.castRingHom ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  simp only [coeff_map]
  exact ((continuous_of_discreteTopology : Continuous (Int.castRingHom ℂ)).tendsto _).comp
    ((WithPiTopology.continuous_coeff ℤ d).tendsto f)

private theorem map_formalUnit (r : ℕ+) :
    Units.map (PowerSeries.map (Int.castRingHom ℂ)).toMonoidHom (formalUnit ℤ r) = formalUnit ℂ r := by
  apply Units.ext
  rw [Units.coe_map]
  change PowerSeries.map (Int.castRingHom ℂ) (formalUnit ℤ r : PowerSeries ℤ) = _
  rw [formalUnit_val, formalUnit_val, map_sub, map_one, map_pow, map_X]

open PrimeEulerProducts in
private theorem hasProd_castReducedProduct (a : Fin hsize → ℤ) :
    HasProd (fun p : (Fin hsize × Bool) × ℕ ↦
      (↑(formalUnit ℂ (degreeIndex hsize p) ^ a p.1.1) : PowerSeries ℂ))
      (PowerSeries.map (Int.castRingHom ℂ) (reducedProduct hsize a)) := by
  let F := fun r : ℕ+ ↦ (↑(formalUnit ℤ r ^ siegelWeight hsize a r) : PowerSeries ℤ)
  have hF : HasProd F (reducedProduct hsize a) := by
    simpa only [F, formalUnit_zpow] using hasProd_reducedProduct hsize a
  have hC := hF.map (PowerSeries.map (Int.castRingHom ℂ)) continuous_castSeries
  have hmiss (r : ℕ+) (hr : r ∉ Set.range (degreeIndex hsize)) : siegelWeight hsize a (r : ℕ) = 0 := by
    have hz : (r : ℕ) % (2*hsize+1) = 0 := by
      by_contra he
      exact hr (degreeIndex_mem_range hsize r he)
    simp [siegelWeight, hz]
  apply (((degreeIndex_injective hsize).hasProd_iff
    (fun r hr ↦ by simp [F, hmiss r hr])).mpr hC).congr_fun
  intro p
  symm
  change PowerSeries.map (Int.castRingHom ℂ)
    (↑(formalUnit ℤ (degreeIndex hsize p) ^ siegelWeight hsize a (degreeIndex hsize p : ℕ)) : PowerSeries ℤ) = _
  rw [weight_degreeIndex]
  change (↑(Units.map (PowerSeries.map (Int.castRingHom ℂ)).toMonoidHom
    (formalUnit ℤ (degreeIndex hsize p) ^ a p.1.1)) : PowerSeries ℂ) = _
  rw [map_zpow, map_formalUnit]

/-- The reduced analytic Siegel product is analytic in the local parameter at zero. -/
theorem analyticAt_reduced (a : Fin hsize → ℤ) : AnalyticAt ℂ (reduced hsize a) 0 := by
  unfold reduced
  apply analyticAt_finsetProd
  intro i _
  exact (analyticAt_factorAt hsize _).fun_zpow (by
    have := i.isLt
    rw [factorAt_zero hsize (by omega) (by omega)]
    exact one_ne_zero)

@[simp] theorem reduced_zero (a : Fin hsize → ℤ) : reduced hsize a 0 = 1 := by
  unfold reduced
  apply Finset.prod_eq_one
  intro i _
  have := i.isLt
  rw [factorAt_zero hsize (by omega) (by omega), one_zpow]

/-- The Taylor series of the reduced product in the local parameter is the integral formal
Euler product mapped to complex coefficients. -/
theorem taylorSeries_reduced (a : Fin hsize → ℤ) :
    taylorSeries (reduced hsize a) 0 =
      PowerSeries.map (Int.castRingHom ℂ) (PrimeEulerProducts.reducedProduct hsize a) := by
  let H := fun q : Fin hsize × Bool ↦
    (↑(halfUnit hsize (label hsize q.1 q.2) (label_pos hsize _ _) ^ a q.1) : PowerSeries ℂ)
  have hh (q : Fin hsize × Bool) : HasProd (fun j : ℕ ↦
      (↑(formalUnit ℂ (degreeIndex hsize (q,j)) ^ a q.1) : PowerSeries ℂ)) (H q) :=
    hasProd_half_zpow hsize (label hsize q.1 q.2) (label_pos hsize q.1 q.2) (a q.1)
  have h : PowerSeries.map (Int.castRingHom ℂ) (PrimeEulerProducts.reducedProduct hsize a) = ∏ q, H q := ((hasProd_castReducedProduct hsize a).prod_fiberwise hh).unique (hasProd_fintype H)
  rw [h, Fintype.prod_prod_type]
  unfold reduced
  rw [taylorSeries_prod _ _ (fun i _ ↦
    (analyticAt_factorAt hsize _).fun_zpow (by
      have := i.isLt
      rw [factorAt_zero hsize (by omega) (by omega)]
      exact one_ne_zero))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_bool]
  have hp := label_pos hsize i true
  have hn := label_pos hsize i false
  have hj := taylorSeries_zpow (analyticAt_half hsize _) (by rw [half_zero hsize hp]; exact one_ne_zero)
    (halfUnit hsize _ hp) (halfUnit_val hsize _ hp).symm (a i)
  have hk := taylorSeries_zpow (analyticAt_half hsize _) (by rw [half_zero hsize hn]; exact one_ne_zero)
    (halfUnit hsize _ hn) (halfUnit_val hsize _ hn).symm (a i)
  rw [← show taylorSeries (fun z ↦ half hsize (label hsize i true) z ^ a i) 0 = H (i,true) from hj,
    ← show taylorSeries (fun z ↦ half hsize (label hsize i false) z ^ a i) 0 = H (i,false) from hk]
  rw [← taylorSeries_mul
    ((analyticAt_half hsize _).fun_zpow (by rw [half_zero hsize hp]; exact one_ne_zero))
    ((analyticAt_half hsize _).fun_zpow (by rw [half_zero hsize hn]; exact one_ne_zero))]
  congr 1
  funext z
  change (half hsize (i.val+1) z * half hsize ((2*hsize+1)-(i.val+1)) z) ^ a i = _
  rw [mul_zpow]
  rfl

#print axioms taylorSeries_reduced

end
end X1191.PrimeEulerTaylor
