import DensityMordellLangActualDyadicFrameTest
import DensityMordellLangActualFramePointChart
import DensityMordellLangActualFactorWordMatrix
import DensityMordellLangWeightedCompatibilityTensorBridge
import DensityMordellLangDyadicFrameExactWords
import DensityMordellLangMonomialChartWords
import DensityMordellLangAuxiliaryTupleBasis

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Cube AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Finset Matrix Height Height.AdmissibleAbsValues
open scoped BigOperators MonObj

namespace GonalityDensity
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

/-- Indices for the actual plus frame. Lift into the common coefficient
universe used by the arithmetic matrix. -/
abbrev nativeAuxFrameIndex (n N : ℕ) := ULift.{u} (Fin n → Fin (N+2))

/-- Indices for the ordinary ambient homogeneous monomials. -/
abbrev nativeAuxMonomialIndex {n : ℕ} (N : ℕ) (w : Fin (n+1) → ℕ) (s t : ℕ) :=
  ULift.{u} (∀ i : Fin (n+1), Sym (Fin (N+2)) (weightedAuxiliaryMultidegree w s t i))

private theorem sum_liftedFrame_equiv {α : Type} {V : Type u} [AddCommMonoid V] [Fintype α]
    (v : α → V) : (∑ x : ULift.{u} α, v x.down) = ∑ x, v x :=
  Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4100000 in
/-- Matrix rows with controlled coefficients test the native auxiliary
compatibility on a genuine weighted product. The adjacent laws are
chosen at the prescribed point and test the same equations generically. -/
theorem exists_nativeDyadicAuxiliary_matrix (D : AbelianProjectiveHeightData J)
    {n N : ℕ} (κ₀ : Fin (n+1) → Type u) [∀ i, Fintype (κ₀ i)] (r₀ D₀ : Fin (n+1) → ℕ)  :
    ∃ B₀ : Fin (n+1) → ℝ, (∀ i, 0 ≤ B₀ i) ∧ ∃ m d : ℕ, 0 < d ∧ ∃ B₁ : ℝ, 0 ≤ B₁ ∧
    ∃ (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
      MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k),
      (∀ r s op b t, (Q r s op b t).IsWeightedHomogeneous
        (Sum.elim (fun _ => 1) (fun _ => 0)) ((2*d)*4^r) ∧ (Q r s op b t).IsWeightedHomogeneous
        (Sum.elim (fun _ => 0) (fun _ => 1)) ((2*d)*4^s)) ∧
      (∀ (r s : ℕ) {I : Type u} [Finite I]
        (op : I → Bool) (b : I → D.index × D.index × D.index)
        (t : I → (Fin d → D.index)) (a : I → ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) →₀ ℕ),
        Height.logHeightAff (fun j => (Q r s (op j) (b j) (t j)).coeff (a j)) ≤ B₁*((4:ℝ)^r+4^s)) ∧
      DyadicFrameTensorEvaluation D m d Q ∧ ActualDyadicFrameTest D m d Q ∧
      ∀ (X : Fin (n+1) → Over B) [IsIntegral (∏ᶜ X).left]
    (e : ∀ i, X i ⟶ J.toOver)
    (idx : Fin (N+2) ≃ D.index) (c : Fin (n+1) → Fin (N+2))
    (U : ∀ i, (X i).left.Opens)
    (hU : ∀ i, U i = ((e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx)
      ⁻¹ᵁ standardFormChart (k := k) (c i))
    (hAff : ∀ i, IsAffineOpen (U i)),
    ∀ F₀ : ∀ i, κ₀ i → MvPolynomial D.index k,
      (∀ i j, ∃ d' ≤ D₀ i, (F₀ i j).IsHomogeneous d') →
      (∀ i, ringKrullDim (MvPolynomial D.index k ⧸ Ideal.span (Set.range (F₀ i))) = r₀ i) →
      ∀ (L : Fin (n+1) → Type u) [∀ i, Field (L i)] [∀ i, Algebra k (L i)]
        [∀ i, Algebra (Sec (X i).hom (U i)) (L i)]
        [∀ i, IsScalarTower k (Sec (X i).hom (U i)) (L i)]
        [∀ i, IsFractionRing (Sec (X i).hom (U i)) (L i)],
      let ρ₀ (i : Fin (n+1)) := IsScalarTower.toAlgHom k (Sec (X i).hom (U i)) (L i)
      let q (i : Fin (n+1)) := affineChartFieldPoint (hAff i) (ρ₀ i).toRingHom
      let g (i : Fin (n+1)) := (e i).left ≫ D.embedding
      let prime (i : Fin (n+1)) := ((q i ≫ g i) (IsLocalRing.closedPoint (L i))).asHomogeneousIdeal.toIdeal
      (∀ i, Ideal.span (Set.range (F₀ i)) ≤ prime i) →
      (∀ i, ringKrullDim (MvPolynomial D.index k ⧸ prime i) = r₀ i) →
      ∀ (Lp : Type u) [Field Lp] [Algebra k Lp]
        (q₀ : Over.mk (Spec.algebraMap k Lp) ⟶ ∏ᶜ X),
      let Y := (∏ᶜ X).left
      letI : Y.Over B := ⟨(∏ᶜ X).hom⟩
      let W := finProductAffineBox (n+1) X U
      ∀ (_ : ⊤ ≤ q₀.left ⁻¹ᵁ W) (r : Fin (n+1) → ℕ) (p t : ℕ),
      let w (i : Fin (n+1)) := 2^r i
      let s := d*p
      let I := nativeAuxFrameIndex.{u} n N
      let A := nativeAuxMonomialIndex.{u} N w s t
      let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
      let h (i : Fin n) :=
        (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫ j
      let D' (i : Fin n) := (InvertibleSheaf.pullback (h i)).obj (projectiveTwistingLine k (N+1) s)
      let M := finTensorLine n D'
      let frame (a : I) := finTensorSection n D' ⊤ (fun i =>
        restrictedHomogeneousFormSection (h i) (projectiveCoordinatePower s (a.down i)))
      let E := weightedAuxiliaryExternalLine e w s t j
      let v (a : I × A) : I → Γ(E.obj, ⊤) :=
        Pi.single a.1 (weightedAuxiliaryExternalMonomial j e w s t a.2.down)
      let degree (i : Fin (n+1)) := weightedAuxiliaryMultidegree w s t i
      let lawDegree (i : Fin (n+1)) := 2*d*4^(r i)
      let fdegree (i : Fin (n+1)) := p * (adjacentFactorMultiplicity i * ((m+1)*lawDegree i))
      let termCount := ∏ i : Fin n, (max (lawDegree i.succ) (lawDegree i.castSucc)+1)^
        (p*Nat.card ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)))
      let H := max 0 (totalWeight k * Real.log ((max 1 (Nat.card A * termCount) : ℕ) : ℝ) +
        (∑ i, (degree i+fdegree i+2)*B₀ i*(1+∑ j, (F₀ i j).logHeight)) +
        ((p : ℝ)*B₁) * ∑ i, (adjacentFactorMultiplicity i : ℝ) * (4:ℝ)^r i)
      ∀ (F : InvertibleSheaf Y) (iso : F.obj ⊗ M.obj ≅ E.obj),
      ∃ (R : Type u) (_ : Fintype R) (Mat : Matrix R (I × A) k),
        (∀ l, Height.logHeight (Mat.row l) ≤ H) ∧
          ∀ z : I × A → k, Mat *ᵥ z = 0 ↔
            externalAuxiliaryCompatibility (k := k) F M E iso frame (∑ a, z a • v a) = 0 := by
  classical
  let := D.finiteIndex
  obtain ⟨B₀,hB₀,hMat⟩ := exists_actualFactor_chartWordMatrix D (N := N) κ₀ r₀ D₀
  obtain ⟨m,d,hd,Q,B₁,hB₁,hD,hCoeff,hLaw,hFrameTest⟩ := exists_actualDyadicFrameTest D
  refine ⟨B₀,hB₀,m,d,hd,B₁,hB₁,Q,hD,hCoeff,hLaw,hFrameTest,?_⟩
  intro X _ e idx c U hU hAff
  intro F₀ hF hR L _ _ _ _ _
  dsimp only
  intro hPrime hPD Lp _ _ q₀ hq r p t
  intro F iso
  let Y := (∏ᶜ X).left
  let : Y.Over B := ⟨(∏ᶜ X).hom⟩
  let W := finProductAffineBox (n+1) X U
  let K (i : Fin (n+1)) := CommAlgCat.of k (L i)
  let ρ₀ (i : Fin (n+1)) := IsScalarTower.toAlgHom k (Sec (X i).hom (U i)) (L i)
  have hρ₀ (i : Fin (n+1)) : Function.Injective (ρ₀ i) :=
    IsFractionRing.injective (Sec (X i).hom (U i)) (L i)
  let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  let w (i : Fin (n+1)) := 2^r i
  let s := d*p
  let I := nativeAuxFrameIndex.{u} n N
  let A := nativeAuxMonomialIndex.{u} N w s t
  let H₀ (i : Fin n) :=
    (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫ j
  let D' (i : Fin n) := (InvertibleSheaf.pullback (H₀ i)).obj (projectiveTwistingLine k (N+1) s)
  let M := finTensorLine n D'
  let frame (a : I) := finTensorSection n D' ⊤ (fun i =>
    restrictedHomogeneousFormSection (H₀ i) (projectiveCoordinatePower s (a.down i)))
  let E := weightedAuxiliaryExternalLine e w s t j
  let v (a : I × A) : I → Γ(E.obj, ⊤) :=
    Pi.single a.1 (weightedAuxiliaryExternalMonomial j e w s t a.2.down)
  let degree (i : Fin (n+1)) := weightedAuxiliaryMultidegree w s t i
  let lawDegree (i : Fin (n+1)) := 2*d*4^(r i)
  let fdegree (i : Fin (n+1)) := p * (adjacentFactorMultiplicity i * ((m+1)*lawDegree i))
  have hW : IsAffineOpen W := (exists_injective_finProductAffineBox_to_tensor (n+1) X U hAff K ρ₀ hρ₀).1
  have hwq : q₀.left (IsLocalRing.closedPoint Lp) ∈ W := hq (by trivial)
  have hgen : genericPoint Y ∈ W := (genericPoint_specializes _).mem_open W.isOpen hwq
  obtain ⟨ρ,hρ,hPres,b,c',hb,hc',l,C,hC,hTest⟩ :=
    exists_weightedAuxiliaryCompatibility_tensorTest j e w s t c K U hU hAff hgen ρ₀ hρ₀ F iso
  have hb' : b ≠ 0 := by
    intro he
    rw [he, Scheme.basicOpen_zero] at hb
    exact hb
  obtain ⟨_,z,_,hz⟩ := exists_actualDyadicFrameNonzero_onPoint D m d Q hLaw X e idx c U hU hW q₀ hq
    r K ρ₀ ρ hρ hPres
  have hCross := (hFrameTest X e r idx c U K hU hAff hW ⟨_,hwq⟩ ρ hρ hPres b hb' c' hc' p l C hC).1
    z (fun i => by obtain ⟨a,_,hA⟩ := hz i; exact ⟨a,hA⟩)
  let P (i : Fin n) (a : D.index) := Q (r i.succ) (r i.castSucc) true (z i) (fun _ => a)
  let V (i : Fin (n+1)) (h : D.index) := ρ₀ i (((e i).left ≫ j).appLE _ (U i) (hU i).le
    (homogeneousFormChartRatio (c i) (projectiveCoordinatePower 1 (idx.symm h))))
  let T (i : Fin (n+1)) (h : D.index) := finFieldTensorInclude k (n+1) K i (V i h)
  let Nword (i : Fin (n+1)) (a : A) : List D.index := (a.down i : Multiset (Fin (N+2))).toList.map idx
  let W' := dyadicFrameTermIndex P p
  let Fword (i : Fin (n+1)) (a : W') := dyadicFrameBlockWord P p a i
  let zCoeff (a : I) (b : W') := dyadicFrameTermCoefficient P p b (fun i => idx (a.down i))
  have hn (i : Fin (n+1)) (a : A) : (Nword i a).length = degree i := by
    simp [Nword,degree]
  have hf (i : Fin (n+1)) (a : W') : (Fword i a).length = fdegree i :=
    dyadicFrameBlockWord_length P lawDegree (fun i a => (hD _ _ _ _ _).1)
      (fun i a => (hD _ _ _ _ _).2) p a i
  obtain ⟨R,hR,Mat,hHeight,hArithmetic⟩ := hMat X e idx c U hU hAff F₀ hF hR L ρ₀ hPrime hPD Nword Fword degree fdegree hn hf zCoeff
  refine ⟨R,hR,Mat,?_,?_⟩
  · intro l'
    have hCard := card_dyadicFrameTermIndex_le P p lawDegree (fun i a => (hD _ _ _ _ _).1)
      (fun i a => (hD _ _ _ _ _).2)
    have hZ := logHeightAff_dyadicFrameTermCoefficient_le_adjacentWeights P p
      (fun x : I × W' => x.2) (fun x i => idx (x.1.down i)) r B₁
      (fun i => hCoeff (r i.succ) (r i.castSucc) (fun _ => true) (fun _ => z i)
        (fun (a : D.index × coefficientSupportPool (P i)) _ => a.1)
        (fun a => a.2.val))
    have hCard' : Nat.card (A × W') ≤ max 1 (Nat.card A * ∏ i : Fin n,
        (max (lawDegree i.succ) (lawDegree i.castSucc)+1)^(p*Nat.card
          ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)))) := by
      rw [Nat.card_prod]
      apply le_trans ?_ (le_max_right _ _)
      apply Nat.mul_le_mul_left
      simpa only [Nat.card_eq_fintype_card] using hCard
    have hlog : Real.log (Nat.card (A × W')) ≤ Real.log
        ((max 1 (Nat.card A * ∏ i : Fin n,
          (max (lawDegree i.succ) (lawDegree i.castSucc)+1)^(p*Nat.card
            ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index))))) : ℕ) := by
      by_cases h : Nat.card (A × W') = 0
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.le_max_left 1 _)
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) (by exact_mod_cast hCard')
    apply (hHeight l').trans
    apply le_trans ?_ (le_max_right _ _)
    have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (totalWeight k))
    exact add_le_add (add_le_add hm (le_refl _)) hZ
  · intro a
    let x (i : Fin n → Fin (N+2)) (a' : ∀ i, Sym (Fin (N+2)) (degree i)) :=
      a (⟨i⟩,⟨a'⟩)
    have hv (i : I) : (∑ t, a t • v t) i =
        ∑ b', x i.down b' • weightedAuxiliaryExternalMonomial j e w s t b' := by
      have h := sum_smul_tupleSingle_apply
        (fun b' : A => weightedAuxiliaryExternalMonomial j e w s t b'.down) a i
      exact h.trans (sum_liftedFrame_equiv (fun b' : ∀ i, Sym (Fin (N+2)) (degree i) =>
        x i.down b' • weightedAuxiliaryExternalMonomial j e w s t b'))
    have hCompat := hTest x
    have hCompat' :
        externalAuxiliaryCompatibility (k := k) F M E iso frame (∑ t, a t • v t) = 0 ↔
        externalAuxiliaryCompatibility (k := k) F M E iso
          (fun q' : Fin n → Fin (N+2) => frame ⟨q'⟩)
          (fun q' => ∑ b', x q' b' • weightedAuxiliaryExternalMonomial j e w s t b') = 0 := by
      have hNumEq : (fun i : I => (∑ t, a t • v t) i) =
          (fun q' => ∑ b', x q' b' • weightedAuxiliaryExternalMonomial j e w s t b') ∘
            (ULift.down : I → _) := funext hv
      have h₁ := externalAuxiliaryCompatibility_reindex_eq_zero_iff (k := k) F M E iso
        (fun q' : Fin n → Fin (N+2) => frame ⟨q'⟩)
        (fun q' => ∑ b', x q' b' • weightedAuxiliaryExternalMonomial j e w s t b')
        (ULift.down : I → _) (fun i => ⟨⟨i⟩,rfl⟩)
      have h₂ := congrArg (fun q : I → Γ(E.obj, ⊤) =>
        externalAuxiliaryCompatibility (k := k) F M E iso frame q = 0) hNumEq
      exact h₂.to_iff.trans h₁
    apply Iff.trans (hArithmetic a)
    apply Iff.trans ?_ hCompat'.symm
    apply Iff.trans ?_ hCompat.symm
    -- Use the exact evaluated word identities on the source charts.
    have hEvalFrame (a' : I) :
        (∑ b' : W', zCoeff a' b' • ∏ i,
            finFieldTensorInclude k (n+1) K i (((Fword i b').map (V i)).prod)) =
        ∏ i : Fin n, (MvPolynomial.aeval (Sum.elim (fun q' : Fin (m+1) → D.index => ∏ t', T i.succ (q' t'))
          (fun q' : Fin (m+1) → D.index => ∏ t', T i.castSucc (q' t')))
            (P i (idx (a'.down i))))^p := by
      rw [eval_dyadicFrame_eq_sum_blockWords P T p]
      apply Finset.sum_congr rfl
      intro b' _
      rw [Algebra.smul_def]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [map_list_prod, List.map_map]
      rfl
    have hEvalNum (a' : A) :
        (∏ i, finFieldTensorInclude k (n+1) K i (((Nword i a').map (V i)).prod)) =
        ∏ i, finFieldTensorInclude k (n+1) K i
          (ρ₀ i (((e i).left ≫ j).appLE _ (U i) (hU i).le
            (homogeneousFormChartRatio (c i)
              (((Pi.basisFun k (Fin (N+2))).symmetricAlgebraHomogeneous (degree i)) (a'.down i))))) := by
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      rw [homogeneousFormChartRatio_monomialWord, map_multiset_prod, map_multiset_prod]
      simp only [Nword, List.map_map, Multiset.prod_map_toList, Multiset.map_map]
      apply congrArg Multiset.prod
      apply Multiset.map_congr rfl
      intro b' _
      dsimp only [V, Function.comp_apply]
      rw [idx.symm_apply_apply]
    have hFactorSum (q' : Fin n → Fin (N+2)) :
        (∑ a' : A, a (⟨q'⟩,a') •
            ∏ i, finFieldTensorInclude k (n+1) K i (((Nword i a').map (V i)).prod)) =
        ∑ b', algebraMap k (finFieldTensor k (n+1) K) (x q' b') *
          ∏ i, finFieldTensorInclude k (n+1) K i
            (ρ₀ i (((e i).left ≫ j).appLE _ (U i) (hU i).le
              (homogeneousFormChartRatio (c i)
                (((Pi.basisFun k (Fin (N+2))).symmetricAlgebraHomogeneous (degree i)) (b' i))))) := by
      rw [← sum_liftedFrame_equiv]
      apply Finset.sum_congr rfl
      intro b' _
      rw [hEvalNum, Algebra.smul_def]
    constructor
    · intro he
      apply (hCross _).mpr
      intro i j'
      have h := he ⟨i⟩ ⟨j'⟩
      exact (congrArg₂ (· * ·) (hFactorSum i) (hEvalFrame ⟨j'⟩)).symm.trans
        (h.trans (congrArg₂ (· * ·) (hFactorSum j') (hEvalFrame ⟨i⟩)))
    · intro he i j'
      have h := (hCross _).mp he i.down j'.down
      exact (congrArg₂ (· * ·) (hFactorSum i.down) (hEvalFrame j')).trans
        (h.trans (congrArg₂ (· * ·) (hFactorSum j'.down) (hEvalFrame i)).symm)

end GonalityDensity

#print axioms GonalityDensity.exists_nativeDyadicAuxiliary_matrix
