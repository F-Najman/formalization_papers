import DensityMordellLangDenominatorFreeActualBoxCut
import DensityMordellLangAffineSpecTensorSections
import DensityMordellLangActualProductHighIndex
import DensityMordellLangWeightedJetRename

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Cube
open scoped ENNReal

namespace GonalityDensity

open MvPolynomial Finset Matrix Height
universe u

variable {k : Type u} [Field k] [NumberField k]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- A nonzero high-index numerator on the tensor of the normalized factors
gives a proper homogeneous cut of one original factor. The degree of the
auxiliary numerator cancels from the weighted arithmetic conclusion. -/
theorem exists_denominatorFree_normalizedTensorCut
    {m N : ℕ} (r : Fin (m+1) → ℕ) (σ : Fin (m+1) → Type u)
    [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)] {η : Fin (m+1) → Type u}
    (index : Fin N ≃ (Σ i, Fin (r i)))
    (B B₀ E₀ C₀ : ℕ) (hC₀ : 1 ≤ C₀) (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
    (Cword θ : ℝ) (hCword : 0 ≤ Cword) (hθ : 0 < θ) :
    ∃ Bcut : ℝ, 0 < Bcut ∧ ∃ C : ℕ, 1 ≤ C ∧
    ∀ (A : Fin (m+1) → CommAlgCat.{u} k) [IsDomain (finFieldTensor k (m+1) A)]
      (f : ∀ i, MvPolynomial (Fin (r i)) k →ₐ[k] A i),
      (∀ i, (f i).toRingHom.Finite) → (∀ i, Function.Injective (f i)) →
    ∀ (x : ∀ i, η i → A i), (∀ i, Algebra.adjoin k (Set.range (x i)) = ⊤) →
    ∀ (frame : ∀ i, Fin (r i+1) → σ i → ℕ), (∀ i l j, frame i l j ≤ B) →
    ∀ (p : ∀ i, Ideal (MvPolynomial (σ i) k)) [∀ i, (p i).IsPrime],
    (∀ i, Function.Injective ((Ideal.Quotient.mkₐ k (p i)).comp
      (projectionPullback (fun j l ↦ (frame i j l : k))))) →
    ∀ (j : ∀ i, Fin (r i+1)) (y : ∀ i, σ i → k),
    (∀ i, MvPolynomial.aeval (y i) (projectionLinearForm (fun l a ↦ (frame i l a : k)) (j i)) ≠ 0) →
    ∀ (τ : ∀ i, A i →ₐ[k] MvPowerSeries (Fin (r i)) k),
    (∀ i l, τ i (f i (MvPolynomial.X l)) =
      MvPowerSeries.C (factorParameterChartCoordinates (k := k) (frame i) (j i) (y i) l) +
        MvPowerSeries.X l) →
    ∀ (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
    (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ)/a i.succ) →
    ∀ D : ℕ, 0 < D →
    let w := fun i : Fin (m+1) ↦ D*(a i)^2
    ∀ {I : Fin (m+1) → Type u} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)],
    ∀ (u : ∀ i, I i → A i) (j₀ : ∀ i, I i), (∀ i, u i (j₀ i) = 1) →
    Fintype.card (∀ i, I i) ≤ B₀ →
    ∀ (δ : ∀ i, MvPolynomial (Fin (r i)) k), (∀ i, δ i ≠ 0) →
    ∀ (M : ∀ i, η i → Matrix (I i) (I i) (MvPolynomial (Fin (r i)) k)),
      (∀ i l j, f i (δ i) * (x i l * u i j) = ∑ t, f i (M i l t j) * u i t) →
      (∀ i l a b t, (M i l a b).degreeOf t ≤ E₀) →
    ∀ {V : Fin (m+1) → Type u} [∀ i, Finite (V i)] (v : ∀ i, V i → k),
      (∀ i l a b t, (M i l a b).coeff t = 0 ∨ ∃ e, (M i l a b).coeff t = v i e) →
    ∀ (S₀ : Fin (m+1) → ℕ), (∀ i l a b, (M i l a b).support.card ≤ S₀ i) →
      (∀ i, Fintype.card (I i) * S₀ i ≤ C₀) →
    ∀ (H : Fin (m+1) → ℝ), (∀ i, 0 ≤ H i) → (∀ i, logHeightAff (v i) ≤ A₀*(1+H i)) →
    ∀ {J : Type u} [Fintype J] (word : ∀ i, J → List (η i)) (c : J → k),
      (∀ i l, (word i l).length = w i) → Fintype.card J ≤ C₀^(1+∑ i, w i) →
    let W := ∑ i, (a i : ℝ)^2*(1+H i)
    logHeightAff c ≤ Cword*D*W →
    ∀ z : finFieldTensor k (m+1) A, z ≠ 0 →
      z = ∑ l, (c l) • ∏ i, ((word i l).map (fun h ↦ finFieldTensorInclude k (m+1) A i (x i h))).prod →
      chartProductTaylor A τ z ∈ weightedJetIdeal (fun i ↦ (w i.1 : ℝ≥0∞)⁻¹) (ENNReal.ofReal θ) →
    ∃ (i : Fin (m+1)) (T : MvPolynomial (σ i) k), T.IsHomogeneous T.totalDegree ∧
      T ∉ p i ∧ MvPolynomial.aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
      (T.totalDegree : ℝ) ≤ Bcut ∧ (a i : ℝ)^2*T.logHeight ≤ Bcut*W := by
  classical
  let θ' := θ/(Nat.card (Fin N)+2 : ℝ)
  have ht' : 0 < θ' := div_pos hθ (by positivity)
  have ht : (↑(Nat.card (Fin N)+2) : ℝ≥0∞) * ENNReal.ofReal θ' = ENNReal.ofReal θ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [θ']
    push_cast
    field_simp
  obtain ⟨At,hAt,C,hC,hCut⟩ := exists_denominatorFree_actualBoxCut_with_order (k := k) (F := k)
    r σ (η := η) index Fin.revPerm B B₀ E₀ C₀ hC₀ A₀ hA₀ θ' ht'
  let K := ∑ i, factorParameterFrameCost k (σ i) (r i) B
  have hK₀ (i : Fin (m+1)) : 0 ≤ factorParameterFrameCost k (σ i) (r i) B := by
    unfold factorParameterFrameCost
    have hB : 0 ≤ Real.log ((B : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have hσ : 0 ≤ Real.log (Fintype.card (σ i)) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    positivity
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ ↦ hK₀ i)
  let Bcut := At*(Cword+4+K)
  have hBcut : At ≤ Bcut := le_mul_of_one_le_right hAt.le (by linarith)
  refine ⟨Bcut,hAt.trans_le hBcut,C,hC,?_⟩
  intro A _ f hf hfi x hx frame hframe p _ hp j y hy τ hτ a ha hgap D hD w
    I _ _ u j₀ hu hB δ hδ M hM hMD V _ v hv S₀ hS₀ hCS H hH hVH J _ word c hw hJ W hCW z hz hzword hJet
  let X := fun i ↦ affineAlgebraOver (A i)
  let U : ∀ i, (X i).left.Opens := fun _ ↦ ⊤
  have hU (i : Fin (m+1)) : IsAffineOpen (U i) := by
    change IsAffineOpen (⊤ : (Spec (CommRingCat.of (A i))).Opens)
    exact isAffineOpen_top _
  let S := Sec (∏ᶜ X).hom (finProductAffineBox (m+1) X U)
  obtain ⟨g,hg⟩ := exists_affineFactorTensor_sectionEquiv A
  let gᵢ (i : Fin (m+1)) : Sec (X i).hom (U i) ≃ₐ[k] A i := affineAlgebraTopSectionsEquiv (A i)
  letI : IsDomain S := g.toMulEquiv.isDomain
  have hinc (i : Fin (m+1)) (c : A i) :
      g (boxFactorCoordinate X U i ((gᵢ i).symm c)) = finFieldTensorInclude k (m+1) A i c := by
    have hh := hg i ((gᵢ i).symm c)
    exact hh.trans (congrArg (finFieldTensorInclude k (m+1) A i) ((gᵢ i).apply_symm_apply c))
  let f' (i : Fin (m+1)) := (gᵢ i).symm.toAlgHom.comp (f i)
  have hf' (i : Fin (m+1)) : (f' i).toRingHom.Finite := (gᵢ i).symm.toRingEquiv.finite.comp (hf i)
  have hfi' (i : Fin (m+1)) : Function.Injective (f' i) := (gᵢ i).symm.injective.comp (hfi i)
  let x' (i : Fin (m+1)) (l : η i) := (gᵢ i).symm (x i l)
  have hx' (i : Fin (m+1)) : Algebra.adjoin k (Set.range (x' i)) = ⊤ := by
    have he : MvPolynomial.aeval (x' i) = (gᵢ i).symm.toAlgHom.comp (MvPolynomial.aeval (R := k) (x i)) := by
      apply MvPolynomial.algHom_ext
      simp [x']
    have hsurj : Function.Surjective (MvPolynomial.aeval (R := k) (x i)) := by
      intro q
      have hh := hx i
      rw [Algebra.adjoin_range_eq_range_aeval] at hh
      exact show q ∈ (MvPolynomial.aeval (R := k) (x i)).range from hh.symm ▸ (by trivial)
    rw [Algebra.adjoin_range_eq_range_aeval,he]
    apply top_unique
    exact fun q _ ↦ (gᵢ i).symm.surjective.comp hsurj q
  let u' (i : Fin (m+1)) (l : I i) := (gᵢ i).symm (u i l)
  have hu' (i : Fin (m+1)) : u' i (j₀ i) = 1 := by simp [u',hu]
  have hM' (i : Fin (m+1)) (l : η i) (b : I i) :
      f' i (δ i) * (x' i l * u' i b) = ∑ t, f' i (M i l t b) * u' i t := by
    simpa only [f',x',u',AlgHom.comp_apply,AlgEquiv.toAlgHom_apply,map_mul,map_sum]
      using congrArg (gᵢ i).symm (hM i l b)
  let z' := g.symm z
  have hz' : z' ≠ 0 := (map_ne_zero_iff g.symm g.symm.injective).mpr hz
  have hzword' : z' = ∑ l, (c l) • ∏ i, ((word i l).map (fun h ↦ boxFactorCoordinate X U i (x' i h))).prod := by
    apply g.injective
    simp only [z',AlgEquiv.apply_symm_apply,map_sum,map_smul,map_prod,map_list_prod,List.map_map,Function.comp_def,x',hinc]
    exact hzword
  let e := MvPowerSeries.renameEquiv k index.symm
  let ψ := e.toAlgHom.comp ((chartProductTaylor A τ).comp g.toAlgHom)
  have hψ (l : Fin N) : ψ (boxFactorCoordinate X U (index l).1 (f' (index l).1 (MvPolynomial.X (index l).2))) =
      MvPowerSeries.C (factorParameterChartCoordinates (k := k)
        (frame (index l).1) (j (index l).1) (y (index l).1) (index l).2) + MvPowerSeries.X l := by
    change e ((chartProductTaylor A τ) (g (boxFactorCoordinate X U (index l).1
      ((gᵢ (index l).1).symm (f (index l).1 (MvPolynomial.X (index l).2)))))) = _
    rw [hinc,chartProductTaylor,finChartTensorLift_include,AlgHom.comp_apply,hτ]
    simp [e,MvPowerSeries.renameEquiv]
  have hjet : ψ z' ∈ weightedJetIdeal (fun l ↦ (w (index l).1 : ℝ≥0∞)⁻¹)
        (((Nat.card (Fin N)+2 : ℕ) : ℝ≥0∞)*ENNReal.ofReal θ') := by
    rw [ht]
    change e (chartProductTaylor A τ (g (g.symm z))) ∈ _
    rw [AlgEquiv.apply_symm_apply,renameEquiv_mem_weightedJetIdeal_iff]
    simpa [Function.comp_def] using hJet
  let L := D * (univ.sup (fun i : Fin (m+1) ↦ (a i)^2))
  have hL (i : Fin (m+1)) : w i ≤ L := Nat.mul_le_mul_left D (le_sup (f := fun i : Fin (m+1) ↦ (a i)^2) (mem_univ i))
  have hwpos (i : Fin (m+1)) : 1 ≤ w i := Nat.succ_le_of_lt (Nat.mul_pos hD (pow_pos (ha i) _))
  have hW₀ (i : Fin (m+1)) : 0 ≤ (a i : ℝ)^2*(1+H i) := mul_nonneg (sq_nonneg _) (by linarith [hH i])
  have hW₁ (i : Fin (m+1)) : (a i : ℝ)^2 ≤ W := by
    have hh : 1 ≤ 1+H i := by linarith [hH i]
    refine (le_mul_of_one_le_right (sq_nonneg (a i : ℝ)) hh).trans ?_
    exact single_le_sum (fun j _ ↦ hW₀ j) (mem_univ i)
  have hW : 1 ≤ W := by
    have h := hW₁ 0
    have h₀ : (1:ℝ) ≤ a 0 := by exact_mod_cast ha 0
    nlinarith
  have hL' : (L : ℝ) ≤ D*W := by
    have hh : ((univ.sup (fun i : Fin (m+1) ↦ (a i)^2) : ℕ) : ℝ) ≤ W := by
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup
        (univ : Finset (Fin (m+1))) Finset.univ_nonempty (fun i ↦ (a i)^2)
      rw [hi]
      exact_mod_cast hW₁ i
    dsimp [L]
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  have hD₁ : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hDW : (1:ℝ) ≤ D*W := one_le_mul_of_one_le_of_one_le hD₁ hW
  have hEst : (∑ i, (w i + 1 : ℝ)*H i) ≤ 2*D*W := by
    calc
      _ ≤ ∑ i, (2*(w i : ℝ))*H i := Finset.sum_le_sum (fun i _ ↦
        mul_le_mul_of_nonneg_right (by
          have hh : (1:ℝ) ≤ w i := by exact_mod_cast hwpos i
          linarith) (hH i))
      _ ≤ ∑ i, (2*(D : ℝ))*((a i : ℝ)^2*(1+H i)) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [w]
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (sq_nonneg (a i : ℝ))]
      _ = _ := by rw [← Finset.mul_sum]
  have h0 : logHeightAff c + ∑ i, (w i + 1 : ℝ)*H i + (L : ℝ)+1 ≤ (Cword+4)*D*W := by
    linarith only [hCW,hEst,hL',hDW,show (Cword+4)*(D:ℝ)*W = Cword*D*W+4*(D:ℝ)*W by ring]
  obtain ⟨i,T,hT,hTp,hTy,hpos,hTD,hTH⟩ :=
    hCut X U hU f' hf' hfi' x' hx' frame hframe p hp j y hy ψ hψ a ha hgap D hD L
      (by simpa [w,Fin.revPerm] using hL)
      u' j₀ hu' hB δ hδ M hM' hMD v hv S₀ hS₀ hCS H hH hVH word c
      (by simpa [w,Fin.revPerm] using hw) (by simpa [w,Fin.revPerm] using hJ)
      z' hz' hzword' (by simpa [w,Fin.revPerm] using hjet)
  have hKT : factorParameterFrameCost k (σ i) (r i) B ≤ K :=
    single_le_sum (fun l _ ↦ hK₀ l) (mem_univ i)
  have hFrame := mul_le_mul hL' hKT (hK₀ i)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (by linarith [hW]))
  have hC := mul_le_mul_of_nonneg_left h0 hAt.le
  have hKF := mul_le_mul_of_nonneg_left hFrame hAt.le
  refine ⟨i,T,hT,hTp,hTy,hpos,hTD.trans hBcut,?_⟩
  have hTH' : (D : ℝ)*(a i : ℝ)^2*T.logHeight ≤
      At*(logHeightAff c + ∑ j, (w j+1 : ℝ)*H j + (L:ℝ) + 1) +
        At*(L:ℝ)*factorParameterFrameCost k (σ i) (r i) B := by
    simpa [w,Fin.revPerm] using hTH
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < D)).mp
  dsimp [Bcut]
  nlinarith only [hTH',hC,hKF,show (D:ℝ)*(At*(Cword+4+K)*W) =
    At*((Cword+4)*D*W) + At*((D:ℝ)*W*K) by ring]

end GonalityDensity

#print axioms GonalityDensity.exists_denominatorFree_normalizedTensorCut
