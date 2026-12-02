import DensityMordellLangLiteralNumeratorGenericValue
import DensityMordellLangLiteralDyadicFrame
import DensityMordellLangActualFramePointChart

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Cube AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Finset MvPolynomial
open scoped BigOperators MonObj

namespace GonalityDensity

universe u

variable {k L : Type u} [Field k] [NumberField k] [Field L] [Algebra k L] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- Write a genuine section's normalized numerators as literal
polynomials on the original variable blocks, and choose the literal
bounded frame at the prescribed point. The same choice tests the
homogeneous cross-products in the actual generic factor tensor. -/
theorem exists_literalAuxiliaryFrameTransfer
    (D : AbelianProjectiveHeightData J) (m d : ℕ)
    (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
      MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k)
    (hd : 0 < d)
    (hD : ∀ r s op b t, (Q r s op b t).IsWeightedHomogeneous
      (Sum.elim (fun _ => 1) (fun _ => 0)) ((2*d)*4^r) ∧ (Q r s op b t).IsWeightedHomogeneous
      (Sum.elim (fun _ => 0) (fun _ => 1)) ((2*d)*4^s))
    (hLaw : DyadicFrameTensorEvaluation D m d Q) (hTest : ActualDyadicFrameTest D m d Q)
    {n N : ℕ} (X : Fin (n+1) → Over B) [IsIntegral (∏ᶜ X).left]
    (e : ∀ i, X i ⟶ J.toOver)
    (idx : Fin (N+2) ≃ D.index) (c : Fin (n+1) → Fin (N+2))
    (U : ∀ i, (X i).left.Opens)
    (hU : ∀ i, U i = ((e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx)
      ⁻¹ᵁ standardFormChart (k := k) (c i))
    (hAff : ∀ i, IsAffineOpen (U i))
    (q₀ : Over.mk (Spec.algebraMap k L) ⟶ ∏ᶜ X)
    (hq : ⊤ ≤ q₀.left ⁻¹ᵁ finProductAffineBox (n+1) X U)
    (K : Fin (n+1) → CommAlgCat.{u} k)
    [∀ i, Algebra (Sec (X i).hom (U i)) (K i)]
    [∀ i, IsScalarTower k (Sec (X i).hom (U i)) (K i)]
    [∀ i, IsFractionRing (Sec (X i).hom (U i)) (K i)]
    (r : Fin (n+1) → ℕ) (p t : ℕ) :
    let w (i : Fin (n+1)) := 2^r i
    let s := d*p
    let deg := weightedAuxiliaryMultidegree w s t
    let I := Fin n → Fin (N+2)
    let Xvars := Σ _ : Fin (n+1), D.index
    let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
    let Y := (∏ᶜ X).left
    letI : Y.Over B := ⟨(∏ᶜ X).hom⟩
    let W := finProductAffineBox (n+1) X U
    let g (i : Fin n) :=
      (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫ j
    let D' (i : Fin n) := (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k (N+1) s)
    let M := finTensorLine n D'
    let frame (a : I) := finTensorSection n D' ⊤ (fun i =>
      restrictedHomogeneousFormSection (g i) (projectiveCoordinatePower s (a i)))
    let E := weightedAuxiliaryExternalLine e w s t j
    ∀ (F : InvertibleSheaf Y) (iso : F.obj ⊗ M.obj ≅ E.obj),
      (⨆ a, M.obj.nonvanishingLocus (frame a)) = ⊤ →
      ∀ {J₀ : Type u} [Fintype J₀]
        (a : J₀ ↪ I × (∀ i, Sym (Fin (N+2)) (deg i))) (z : J₀ → k)
        (s₀ : Γ(F.obj, ⊤)), s₀ ≠ 0 →
      externalAuxiliaryNumeratorTuple (k := k) F M E iso frame s₀ =
        (fun f => ∑ x, if (a x).1 = f then z x •
          weightedAuxiliaryExternalMonomial j e w s t (a x).2 else 0) →
      ∀ (_ : ∃ i, z i = 1),
      letI := D.finiteIndex
      let ρ₀ (i : Fin (n+1)) := IsScalarTower.toAlgHom k (Sec (X i).hom (U i)) (K i)
      let Z (h : Xvars) := ((e h.1).left ≫ j).appLE _ (U h.1) (hU h.1).le
        (homogeneousFormChartRatio (c h.1) (projectiveCoordinatePower 1 (idx.symm h.2)))
      let V (h : Xvars) := finFieldTensorInclude k (n+1) K h.1 (ρ₀ h.1 (Z h))
      let Vchart (h : Xvars) : Sec (∏ᶜ X).hom W :=
        pullA (X h.1).hom (∏ᶜ X).hom (Pi.π X h.1).left (Over.w (Pi.π X h.1))
          (finProductAffineBox_le X U h.1) (Z h)
      let A (f : I) := literalAuxiliaryNumerator deg idx a z f
      ∃ (χ : Sec (∏ᶜ X).hom W →ₐ[k] L) (b : Fin n → D.index × D.index × D.index),
        (∃ hW : IsAffineOpen W, affineChartFieldPoint hW χ.toRingHom = q₀.left) ∧
        let P (i : Fin n) (x : D.index) := Q (r i.succ) (r i.castSucc) true (b i) (fun _ => x)
        let B' (f : I) := literalDyadicFrameSigma P p (fun i => idx (f i))
        (∃ f, aeval (fun h => χ (Vchart h)) (B' f) ≠ 0) ∧
        (∃ f, aeval V (A f) ≠ 0) ∧
        (∀ f g', aeval V (A f * B' g' - A g' * B' f) = 0) ∧
        (∃ f v, v ∈ (A f).support ∧ (A f).coeff v = 1) ∧
        (∀ f i, (A f).IsWeightedHomogeneous (fun q : Xvars => if q.1 = i then 1 else 0) (deg i)) ∧
        (∀ f i, (B' f).IsWeightedHomogeneous (fun q : Xvars => if q.1 = i then 1 else 0)
          (p * (adjacentFactorMultiplicity i * ((m+1)*(2*d*4^(r i)))))) ∧
        ∀ {H : Type u} [Finite H] (f : H → I) (v : H → Xvars →₀ ℕ),
          Height.logHeightAff (fun h => (A (f h)).coeff (v h)) ≤ Height.logHeightAff z := by
  classical
  let := D.finiteIndex
  dsimp only
  intro F iso hCover J₀ _ a z s₀ hs₀ hNum hz
  let w (i : Fin (n+1)) := 2^r i
  let s := d*p
  let deg := weightedAuxiliaryMultidegree w s t
  let I := Fin n → Fin (N+2)
  let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  let Y := (∏ᶜ X).left
  let : Y.Over B := ⟨(∏ᶜ X).hom⟩
  let W := finProductAffineBox (n+1) X U
  let g (i : Fin n) := (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫ j
  let D' (i : Fin n) := (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k (N+1) s)
  let M := finTensorLine n D'
  let frame (a : I) := finTensorSection n D' ⊤ (fun i =>
    restrictedHomogeneousFormSection (g i) (projectiveCoordinatePower s (a i)))
  let E := weightedAuxiliaryExternalLine e w s t j
  let ρ₀ (i : Fin (n+1)) := IsScalarTower.toAlgHom k (Sec (X i).hom (U i)) (K i)
  have hρ₀ (i : Fin (n+1)) : Function.Injective (ρ₀ i) :=
    IsFractionRing.injective (Sec (X i).hom (U i)) (K i)
  let num (f : I) : Γ(E.obj, ⊤) := ∑ x, if (a x).1 = f then z x •
    weightedAuxiliaryExternalMonomial j e w s t (a x).2 else 0
  let V (h : Σ _ : Fin (n+1), D.index) :=
    finFieldTensorInclude k (n+1) K h.1 (ρ₀ h.1 (((e h.1).left ≫ j).appLE _ (U h.1)
      (hU h.1).le (homogeneousFormChartRatio (c h.1) (projectiveCoordinatePower 1 (idx.symm h.2)))))
  have hmem : q₀.left (IsLocalRing.closedPoint L) ∈ W := hq (by trivial)
  have hne : Nonempty W := ⟨_,hmem⟩
  have hgen : genericPoint Y ∈ W := (genericPoint_specializes _).mem_open W.isOpen hmem
  have hW : IsAffineOpen W := (exists_injective_finProductAffineBox_to_tensor (n+1) X U hAff K ρ₀ hρ₀).1
  obtain ⟨ρ,bE,hE,hρ,hPres,hVal,hNz⟩ :=
    exists_literalNumerator_genericValue D X e idx c U hU hAff hne K ρ₀ hρ₀ w s t a z
  have hEne : ∃ f, num f ≠ 0 := by
    by_contra! h
    apply hs₀
    apply (externalAuxiliaryCompatibilityKernelEquiv (k := k) F M E iso frame hCover).injective
    apply Subtype.ext
    change externalAuxiliaryNumeratorTuple (k := k) F M E iso frame s₀ =
      externalAuxiliaryNumeratorTuple (k := k) F M E iso frame 0
    rw [hNum,map_zero]
    exact funext h
  have hCompat : externalAuxiliaryCompatibility (k := k) F M E iso frame num = 0 := by
    change externalAuxiliaryNumeratorTuple (k := k) F M E iso frame s₀ = num at hNum
    rw [← hNum]
    exact ((externalAuxiliaryCompatibilityKernelEquiv (k := k) F M E iso frame hCover) s₀).property
  obtain ⟨b,v,hb,hv,l,C,hC,hTestC⟩ :=
    exists_actualPlusFrameCompatibility_cleared g s F E iso hW hgen bE hE ρ.toRingHom hρ
  have hb' : b ≠ 0 := by
    intro he
    rw [he, Scheme.basicOpen_zero] at hb
    exact hb
  obtain ⟨χ,z',hχ,hz'⟩ := exists_actualDyadicFrameNonzero_onPoint D m d Q hLaw X e idx c U hU hW q₀ hq
    r K ρ₀ ρ hρ hPres
  have hCross := (hTest X e r idx c U K hU hAff hW hne ρ hρ hPres b hb' v hv p l C hC).1
    z' (fun i => by obtain ⟨j',_,hj'⟩ := hz' i; exact ⟨j',hj'⟩)
  refine ⟨χ,z',⟨hW,hχ⟩,?_,hNz.mp hEne,?_,
    exists_coeff_one_literalAuxiliaryNumerator deg idx a z hz,
    fun f i => literalAuxiliaryNumerator_isWeightedHomogeneous deg idx a z f i,?_,
    fun f v' => logHeightAff_literalAuxiliaryNumerator_coefficients_le deg idx a z f v'⟩
  · have hh (i : Fin n) : ∃ j', _ := hz' i
    choose j' hj' _ using hh
    refine ⟨j',?_⟩
    rw [aeval_literalDyadicFrameSigma]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero p (hj' i))
  · intro f g'
    rw [map_sub,map_mul,map_mul,sub_eq_zero,aeval_literalDyadicFrameSigma,aeval_literalDyadicFrameSigma]
    have h := (hTestC num).mp hCompat
    have hh := (hCross (fun f => aeval V (literalAuxiliaryNumerator deg idx a z f))).mp
      (fun i j' => (congrArg₂ (· * ·) (hVal i) rfl).symm.trans
        ((h i j').trans (congrArg₂ (· * ·) (hVal j') rfl))) f g'
    exact hh
  · intro f i
    exact literalDyadicFrameSigma_isWeightedHomogeneous _ (fun j => 2*d*4^(r j))
      (fun _ _ => (hD _ _ _ _ _).1) (fun _ _ => (hD _ _ _ _ _).2) p _ i

end GonalityDensity

#print axioms GonalityDensity.exists_literalAuxiliaryFrameTransfer
