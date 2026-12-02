import DensityMordellLangActualBoxBlockMatrix
import DensityMordellLangUniformBlockSectionProjection
import DensityMordellLangActualParameterProductCut

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Cube
open scoped ENNReal

namespace GonalityDensity

open MvPolynomial Finset Matrix Height
universe u

variable {k F : Type u} [Field k] [NumberField k] [Field F] [Algebra k F]
local notation "Base" => Spec (CommRingCat.of k)

attribute [local instance] FractionRing.liftAlgebra

set_option maxHeartbeats 2100000 in
/-- The denominator-free section projection and the product theorem on the
actual product affine box. The input matrices represent multiplication in
the selected factor chart rings and have uniform bounds before tensoring. -/
theorem exists_denominatorFree_actualBoxCut_with_order
    {m N : ℕ} (r : Fin (m+1) → ℕ) (σ : Fin (m+1) → Type u)
    [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)] {η : Fin (m+1) → Type u}
    (index : Fin N ≃ (Σ i, Fin (r i)))
    (order : Equiv.Perm (Fin (m+1))) (B B₀ E₀ C₀ : ℕ) (hC₀ : 1 ≤ C₀) (A₀ : ℝ) (hA₀ : 0 ≤ A₀) (θ : ℝ) (hθ : 0 < θ) :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, 1 ≤ C ∧
    ∀ (X : Fin (m+1) → Over Base) (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i)),
    let S := Sec (∏ᶜ X).hom (finProductAffineBox (m+1) X U)
    ∀ [IsDomain S],
    ∀ (f : ∀ i, MvPolynomial (Fin (r i)) k →ₐ[k] Sec (X i).hom (U i))
      (_ : ∀ i, (f i).toRingHom.Finite) (_ : ∀ i, Function.Injective (f i))
      (x : ∀ i, η i → Sec (X i).hom (U i)) (_ : ∀ i, Algebra.adjoin k (Set.range (x i)) = ⊤)
      (frame : ∀ i, Fin (r i+1) → σ i → ℕ) (_ : ∀ i l j, frame i l j ≤ B),
    ∀ (p : ∀ i, Ideal (MvPolynomial (σ i) k)) [∀ i, (p i).IsPrime],
    (∀ i, Function.Injective ((Ideal.Quotient.mkₐ k (p i)).comp
      (projectionPullback (fun j l ↦ (frame i j l : k))))) →
    ∀ (j : ∀ i, Fin (r i+1)) (y : ∀ i, σ i → F),
    (∀ i, MvPolynomial.aeval (y i) (projectionLinearForm (fun l a ↦ (frame i l a : k)) (j i)) ≠ 0) →
    ∀ (φ : S →ₐ[k] MvPowerSeries (Fin N) F),
    (∀ l, φ (boxFactorCoordinate X U (index l).1 (f (index l).1 (MvPolynomial.X (index l).2))) =
      MvPowerSeries.C (factorParameterChartCoordinates (k := k)
        (frame (index l).1) (j (index l).1) (y (index l).1) (index l).2) + MvPowerSeries.X l) →
    ∀ (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
    (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ)/a i.succ) →
    ∀ D : ℕ, 0 < D →
    let w := fun i : Fin (m+1) ↦ D*(a (order i).rev)^2
    ∀ L₀ : ℕ, (∀ i, w i ≤ L₀) →
    ∀ {I : Fin (m+1) → Type u} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)],
    ∀ (u : ∀ i, I i → Sec (X i).hom (U i)) (j₀ : ∀ i, I i), (∀ i, u i (j₀ i) = 1) →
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
    ∀ z : S, z ≠ 0 →
      z = ∑ l, (c l) • ∏ i, ((word i l).map (fun h ↦ boxFactorCoordinate X U i (x i h))).prod →
      φ z ∈ weightedJetIdeal (fun l ↦ (w (index l).1 : ℝ≥0∞)⁻¹)
        (((Nat.card (Fin N)+2 : ℕ) : ℝ≥0∞)*ENNReal.ofReal θ) →
    let H₀ := logHeightAff c + ∑ i, (w i + 1 : ℝ) * H i
    ∃ (i : Fin (m+1)) (T : MvPolynomial (σ i) k), T.IsHomogeneous T.totalDegree ∧
      T ∉ p i ∧ MvPolynomial.aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
      (T.totalDegree : ℝ) ≤ A ∧ (w i : ℝ)*T.logHeight ≤
        A*(H₀+L₀+1) + A*L₀*factorParameterFrameCost k (σ i) (r i) B := by
  classical
  obtain ⟨Cnorm,hCnorm,hnorm⟩ :=
    exists_uniform_blockSectionProjection (k := k) (κ := Fin (m+1)) N B₀ E₀ C₀ hC₀ A₀ hA₀
  let scale : ℝ := Cnorm * (m+1)
  obtain ⟨A,hA,C,hC,hcut⟩ := exists_actual_parameter_product_cut_with_order (k := k) (F := F)
    r σ index order B (B₀*E₀) scale θ hθ
  refine ⟨A,hA,C,hC,?_⟩
  intro X U hU S _ f hfinite hinj x hx frame hframe p _ hp j y hy φ hφ a ha hgap D hD w L₀ hL
    I _ _ u j₀ hu hB δ hδ M hM hMD V _ v hv S₀ hS₀ hC₀' H hH hVH J _ word c hw hJ z hz hword hjet H₀
  let R := MvPolynomial (Fin N) k
  let K := FractionRing R
  let L := FractionRing S
  let g := reindexedBoxParameterMap X U index f
  have hg := reindexedBoxParameterMap_finite_injective X U hU index f hfinite hinj
  letI : Algebra R S := g.toRingHom.toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun b ↦ (g.commutes b).symm
  letI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hg.2
  obtain ⟨hKL,hxL⟩ := finite_functionField_reindexedBox X U hU index f hfinite hinj x hx
  letI : Module.Finite K L := hKL
  let ψ : S →ₐ[R] L := (Algebra.ofId S L).restrictScalars R
  have hψ : Function.Injective ψ := IsFractionRing.injective S L
  let xL (i : Fin (m+1)) (a : η i) : L := ψ (boxFactorCoordinate X U i (x i a))
  let uL (i : Fin (m+1)) (a : I i) : L := ψ (boxFactorCoordinate X U i (u i a))
  have huL (i : Fin (m+1)) : uL i (j₀ i) = 1 := by
    simp [uL,hu,boxFactorCoordinate]
  let Δ := fun i ↦ MvPolynomial.rename (boxParameterEmbedding index i) (δ i)
  let T (i : Fin (m+1)) (l : η i) : Matrix (I i) (I i) R :=
    fun a b ↦ MvPolynomial.rename (boxParameterEmbedding index i) (M i l a b)
  have hΔ (i : Fin (m+1)) : algebraMap R K (Δ i) ≠ 0 := by
    apply (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
    exact (map_ne_zero_iff _ (MvPolynomial.rename_injective _ (boxParameterEmbedding index i).injective)).mpr (hδ i)
  have hSM (t : R) : algebraMap K L (algebraMap R K t) = ψ (g t) := by
    rw [← IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R S L]
    rfl
  have hT (i : Fin (m+1)) (l : η i) (j : I i) :
      algebraMap R K (Δ i) • (xL i l * uL i j) = ∑ t, algebraMap R K (T i l t j) • uL i t := by
    have hh := congrArg ψ (reindexedBox_lift_matrix X U index f u x δ M hM i l j)
    simpa only [map_mul,map_sum,Algebra.smul_def,hSM,xL,uL] using hh
  have hcSM (a : k) : algebraMap K L (algebraMap R K (MvPolynomial.C a)) = algebraMap k L a := by
    rw [hSM]
    exact ((ψ.restrictScalars k).comp g).commutes a
  have hwL : ψ z = ∑ l, algebraMap R K (MvPolynomial.C (c l)) • ∏ i, ((word i l).map (xL i)).prod := by
    let ψk := ψ.restrictScalars k
    change ψk z = _
    rw [hword,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hp : ψk (∏ i, ((word i l).map (fun h ↦ boxFactorCoordinate X U i (x i h))).prod) =
        ∏ i, ((word i l).map (xL i)).prod := by
      simp only [map_prod,map_list_prod,List.map_map,xL,ψk,AlgHom.restrictScalars_apply,Function.comp_def]
    calc
      _ = (c l) • ∏ i, ((word i l).map (xL i)).prod := by rw [map_smul,hp]
      _ = _ := by rw [Algebra.smul_def,Algebra.smul_def,hcSM]
  let par (l : Fin N) := factorParameterChartCoordinates (k := k)
    (frame (index l).1) (j (index l).1) (y (index l).1) (index l).2
  have hφ' (l : Fin N) : φ (algebraMap R S (MvPolynomial.X l)) =
      MvPowerSeries.C (par l) + MvPowerSeries.X l := by
    change φ (g (MvPolynomial.X l)) = _
    rw [reindexedBoxParameterMap_X]
    exact hφ l
  have hTD (t : Fin N) (i : Fin (m+1)) (l : η i) (a b : I i) :
      (T i l a b).degreeOf t ≤ (if i = (index t).1 then E₀ else 0) := by
    simpa only [T, mem_range_boxParameterEmbedding] using
      degreeOf_rename_le_block (boxParameterEmbedding index i) (M i l a b) E₀ (hMD i l a b) t
  have hTV (i : Fin (m+1)) (l : η i) (a b : I i) (t : Fin N →₀ ℕ) :
      (T i l a b).coeff t = 0 ∨ ∃ e, (T i l a b).coeff t = v i e := by
    rcases coeff_rename_from_source (boxParameterEmbedding index i) (M i l a b) t with he|⟨t',ht⟩
    · exact Or.inl he
    · exact ht.symm ▸ hv i l a b t'
  have hTS (i : Fin (m+1)) (l : η i) (a b : I i) : (T i l a b).support.card ≤ S₀ i := by
    dsimp [T]
    rw [support_rename_of_injective (boxParameterEmbedding index i).injective]
    exact Finset.card_image_le.trans (hS₀ i l a b)
  let t₀ := ((Nat.card (Fin N)+2 : ℕ) : ℝ≥0∞)*ENNReal.ofReal θ
  obtain ⟨Q,hQ,hQi,hQD,hQH⟩ := hnorm ψ hψ uL j₀ huL xL hxL par φ hφ'
    (fun l ↦ w (index l).1) t₀ z hz hjet T Δ hΔ hT word c w hw hwL hJ hB
    (fun l ↦ (index l).1) (fun _ ↦ E₀) (fun _ ↦ le_rfl) hTD v hTV S₀ hTS hC₀' H hH hVH
  have hH₀ : 0 ≤ H₀ := by
    exact add_nonneg (logHeightAff_nonneg _) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hH i))
  have hSum : (∑ i, (w i + 1 : ℝ)) ≤ (m+1 : ℝ)*(L₀+1) := by
    calc
      _ ≤ ∑ _i : Fin (m+1), (L₀+1 : ℝ) := Finset.sum_le_sum
        (fun i _ ↦ add_le_add_left (by exact_mod_cast hL i : (w i : ℝ) ≤ L₀) 1)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hQbudget : Q.logHeight ≤ scale*(H₀+L₀+1) := by
    dsimp [scale]
    rw [mul_assoc]
    refine hQH.trans (mul_le_mul_of_nonneg_left ?_ hCnorm)
    have hm : (1 : ℝ) ≤ m+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have he : logHeightAff c + ∑ i, (w i + 1 : ℝ) * (1+H i) =
        H₀ + ∑ i, (w i + 1 : ℝ) := by
      simp only [H₀,mul_add,mul_one,Finset.sum_add_distrib]
      ring
    rw [he]
    nlinarith only [hSum,hH₀, mul_nonneg (sub_nonneg.mpr hm) hH₀]
  exact hcut frame hframe p hp j y hy a ha hgap D hD L₀ hL Q H₀ hQ hH₀ hQD hQbudget hQi

theorem exists_denominatorFree_actualBoxCut
    {m N : ℕ} (r : Fin (m+1) → ℕ) (σ : Fin (m+1) → Type u)
    [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    (index : Fin N ≃ (Σ i, Fin (r i)))
    (B B₀ E₀ C₀ : ℕ) (hC₀ : 1 ≤ C₀) (A₀ : ℝ) (hA₀ : 0 ≤ A₀) (θ : ℝ) (hθ : 0 < θ) :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, 1 ≤ C ∧
    ∀ (X : Fin (m+1) → Over Base) (U : ∀ i, (X i).left.Opens) (hU : ∀ i, IsAffineOpen (U i)),
    let S := Sec (∏ᶜ X).hom (finProductAffineBox (m+1) X U)
    ∀ [IsDomain S],
    ∀ (f : ∀ i, MvPolynomial (Fin (r i)) k →ₐ[k] Sec (X i).hom (U i))
      (_ : ∀ i, (f i).toRingHom.Finite) (_ : ∀ i, Function.Injective (f i))
      (x : ∀ i, σ i → Sec (X i).hom (U i)) (_ : ∀ i, Algebra.adjoin k (Set.range (x i)) = ⊤)
      (frame : ∀ i, Fin (r i+1) → σ i → ℕ) (_ : ∀ i l j, frame i l j ≤ B),
    ∀ (p : ∀ i, Ideal (MvPolynomial (σ i) k)) [∀ i, (p i).IsPrime],
    (∀ i, Function.Injective ((Ideal.Quotient.mkₐ k (p i)).comp
      (projectionPullback (fun j l ↦ (frame i j l : k))))) →
    ∀ (j : ∀ i, Fin (r i+1)) (y : ∀ i, σ i → F),
    (∀ i, MvPolynomial.aeval (y i) (projectionLinearForm (fun l a ↦ (frame i l a : k)) (j i)) ≠ 0) →
    ∀ (φ : S →ₐ[k] MvPowerSeries (Fin N) F),
    (∀ l, φ (boxFactorCoordinate X U (index l).1 (f (index l).1 (MvPolynomial.X (index l).2))) =
      MvPowerSeries.C (factorParameterChartCoordinates (k := k)
        (frame (index l).1) (j (index l).1) (y (index l).1) (index l).2) + MvPowerSeries.X l) →
    ∀ (a : Fin (m+1) → ℕ), (∀ i, 0 < a i) →
    (∀ i : Fin m, (C : ℝ) ≤ (a i.castSucc : ℝ)/a i.succ) →
    ∀ D : ℕ, 0 < D →
    let w := fun i : Fin (m+1) ↦ D*(a i.rev)^2
    ∀ L₀ : ℕ, (∀ i, w i ≤ L₀) →
    ∀ {I : Fin (m+1) → Type u} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)],
    ∀ (u : ∀ i, I i → Sec (X i).hom (U i)) (j₀ : ∀ i, I i), (∀ i, u i (j₀ i) = 1) →
    Fintype.card (∀ i, I i) ≤ B₀ →
    ∀ (δ : ∀ i, MvPolynomial (Fin (r i)) k), (∀ i, δ i ≠ 0) →
    ∀ (M : ∀ i, σ i → Matrix (I i) (I i) (MvPolynomial (Fin (r i)) k)),
      (∀ i l j, f i (δ i) * (x i l * u i j) = ∑ t, f i (M i l t j) * u i t) →
      (∀ i l a b t, (M i l a b).degreeOf t ≤ E₀) →
    ∀ {V : Fin (m+1) → Type u} [∀ i, Finite (V i)] (v : ∀ i, V i → k),
      (∀ i l a b t, (M i l a b).coeff t = 0 ∨ ∃ e, (M i l a b).coeff t = v i e) →
    ∀ (S₀ : Fin (m+1) → ℕ), (∀ i l a b, (M i l a b).support.card ≤ S₀ i) →
      (∀ i, Fintype.card (I i) * S₀ i ≤ C₀) →
    ∀ (H : Fin (m+1) → ℝ), (∀ i, 0 ≤ H i) → (∀ i, logHeightAff (v i) ≤ A₀*(1+H i)) →
    ∀ {J : Type u} [Fintype J] (word : ∀ i, J → List (σ i)) (c : J → k),
      (∀ i l, (word i l).length = w i) → Fintype.card J ≤ C₀^(1+∑ i, w i) →
    ∀ z : S, z ≠ 0 →
      z = ∑ l, (c l) • ∏ i, ((word i l).map (fun h ↦ boxFactorCoordinate X U i (x i h))).prod →
      φ z ∈ weightedJetIdeal (fun l ↦ (w (index l).1 : ℝ≥0∞)⁻¹)
        (((Nat.card (Fin N)+2 : ℕ) : ℝ≥0∞)*ENNReal.ofReal θ) →
    let H₀ := logHeightAff c + ∑ i, (w i + 1 : ℝ) * H i
    ∃ (i : Fin (m+1)) (T : MvPolynomial (σ i) k), T.IsHomogeneous T.totalDegree ∧
      T ∉ p i ∧ MvPolynomial.aeval (y i) T = 0 ∧ 0 < T.totalDegree ∧
      (T.totalDegree : ℝ) ≤ A ∧ (w i : ℝ)*T.logHeight ≤
        A*(H₀+L₀+1) + A*L₀*factorParameterFrameCost k (σ i) (r i) B :=
  exists_denominatorFree_actualBoxCut_with_order r σ (η := σ) index (Equiv.refl _) B B₀ E₀ C₀ hC₀ A₀ hA₀ θ hθ

end GonalityDensity

#print axioms GonalityDensity.exists_denominatorFree_actualBoxCut

#print axioms GonalityDensity.exists_denominatorFree_actualBoxCut_with_order
