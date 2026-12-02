import DensityMordellLangActualNativeRankRay
import DensityMordellLangLiteralAuxiliaryFrameTransfer
import DensityMordellLangLiteralNumeratorFromNormalizedBasis
import DensityMordellLangNativeAuxiliaryLinearBudget

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Cube AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Finset Matrix Height Height.AdmissibleAbsValues MvPolynomial
open scoped BigOperators MonObj

namespace GonalityDensity
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem nativeWeightedPlusFrame_cover {Y : Scheme.{u}} {n N : ℕ}
    (g : Fin n → (Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N+1) → k)))) (s : ℕ) :
    let D (i : Fin n) := (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k N s)
    (⨆ a : Fin n → Fin (N+1), (finTensorLine n D).obj.nonvanishingLocus
      (finTensorSection n D ⊤ (fun i =>
        restrictedHomogeneousFormSection (g i) (projectiveCoordinatePower s (a i))))) = ⊤ := by
  dsimp only
  apply top_unique
  intro y _
  let V := Fin (N+1) → k
  let H := TauCeti.SymmetricAlgebra.homogeneousSubmodule k V
  let b := Pi.basisFun k (Fin (N+1))
  have hCover : (⨆ a, Proj.basicOpen H (_root_.SymmetricAlgebra.ι k V (b a))) = ⊤ :=
    iSup_basicOpen_ι_eq_top k V b (Module.Basis.span_eq b)
  have hh (i : Fin n) : ∃ a : Fin (N+1), g i y ∈
      Proj.basicOpen H (projectiveCoordinatePower (k := k) s a).val := by
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (hCover.symm ▸ TopologicalSpace.Opens.mem_top (g i y))
    exact ⟨a, Proj.le_basicOpen_pow H (_root_.SymmetricAlgebra.ι k V (b a)) s ha⟩
  choose a ha using hh
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ?_⟩
  rw [mem_nonvanishingLocus_finTensorSection]
  simp only [nonvanishingLocus_restrictedHomogeneousFormSection, TopologicalSpace.Opens.mem_top, true_and]
  exact ha

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The selected projective component tuple has a literal bounded auxiliary
numerator and frame on a common prescribed degree ray. -/
theorem exists_uniform_actualLiteralAuxiliary (D : AbelianProjectiveHeightData J)
    {n N : ℕ} (κ₀ : Fin (n+1) → Type u) [∀ i, Fintype (κ₀ i)] (r₀ D₀ : Fin (n+1) → ℕ) 
    (hn : 0 < n) (dimensions : Fin (n+1) → ℕ) (hDimPos : 0 < ∑ i, dimensions i)
    (β : Fin (n+1) → ℝ) (hβ : ∀ i, 0 ≤ β i) (idx : Fin (N+2) ≃ D.index) :
    let a := ∑ i, dimensions i
    let T := (2:ℝ)^a * ∏ i, β i
    let ε := min 1 (1/(4*(a.factorial:ℝ)*((a:ℝ)*T*2^(a-1)+1)))
    ∃ m d : ℕ, 0 < d ∧ ∃ C ≥ 0, 0 < ε ∧
      ∃ (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
        MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k),
      DyadicFrameTensorEvaluation D m d Q ∧
      ∀ (X : Fin (n+1) → Over B) [IsIntegral (∏ᶜ X).left]
    (e : ∀ i, X i ⟶ J.toOver) [∀ i, IsClosedImmersion (e i).left]
    (hG : ∀ i, GeometricallyIntegral (X i).hom)
    (hDim : ∀ i, topologicalKrullDim (X i).left = (dimensions i : WithBot ℕ∞))
    (hCap : ∀ i, HasFactorEulerDegreeBound (X i)
      (LineBundleClass.pullback (e i).left (LineBundleClass.pullback D.embedding
        (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1)))) (dimensions i) (β i))
    (hFinite : let f := (weightedAbelianDifference e (fun _ => 1)).left
      ∃ V : f.image.Opens, (V : Set f.image).Nonempty ∧ IsFinite (f.toImage ∣_ V) ∧ Surjective (f.toImage ∣_ V))
    (c : Fin (n+1) → Fin (N+2))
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
      ∀ (_ : ⊤ ≤ q₀.left ⁻¹ᵁ W) (r : Fin (n+1) → ℕ)
        (multiple minimum : ℕ) (_ : 0 < multiple),

      let w (i : Fin (n+1)) := 2^r i
      let Xvars := Σ _ : Fin (n+1), D.index
      let I := Fin n → Fin (N+2)
      let K (i : Fin (n+1)) := CommAlgCat.of k (L i)
      let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
      let Z (h : Xvars) := ((e h.1).left ≫ j).appLE _ (U h.1) (hU h.1).le
        (homogeneousFormChartRatio (c h.1) (projectiveCoordinatePower 1 (idx.symm h.2)))
      let V (h : Xvars) := finFieldTensorInclude k (n+1) K h.1 (ρ₀ h.1 (Z h))
      let Vchart (h : Xvars) : Sec (∏ᶜ X).hom W :=
        pullA (X h.1).hom (∏ᶜ X).hom (Pi.π X h.1).left (Over.w (Pi.π X h.1))
          (finProductAffineBox_le X U h.1) (Z h)
      ∃ S t : ℕ, 0 < S ∧ multiple ∣ S ∧ minimum ≤ S ∧ ε/2*(S:ℝ) ≤ t ∧ t ≤ S ∧
        ∃ (Bdegree : Fin (n+1) → ℕ) (A B' : I → MvPolynomial Xvars k)
          (χ : Sec (∏ᶜ X).hom W →ₐ[k] Lp),
        (∃ hW : IsAffineOpen W, affineChartFieldPoint hW χ.toRingHom = q₀.left) ∧
        (∃ f, aeval (fun h => χ (Vchart h)) (B' f) ≠ 0) ∧
        (∃ f, aeval V (A f) ≠ 0) ∧
        (∀ f g', aeval V (A f * B' g' - A g' * B' f) = 0) ∧
        (∃ f v, v ∈ (A f).support ∧ (A f).coeff v = 1) ∧
        (∀ f i, (A f).IsWeightedHomogeneous (fun q : Xvars => if q.1 = i then 1 else 0)
          (weightedAuxiliaryMultidegree w S t i)) ∧
        (∀ f i, (B' f).IsWeightedHomogeneous (fun q : Xvars => if q.1 = i then 1 else 0) (Bdegree i)) ∧
        (∀ i, Bdegree i ≤ 4*(m+1)*S*(w i)^2) ∧
        (∃ (p : ℕ) (chart : Fin n → D.index × D.index × D.index), S = d*p ∧
          ∀ f, B' f = literalDyadicFrameSigma
            (fun i x => Q (r i.succ) (r i.castSucc) true (chart i) (fun _ => x)) p
            (fun i => idx (f i))) ∧
        ∀ {H : Type u} [Finite H] (f : H → I) (v : H → Xvars →₀ ℕ),
          Height.logHeightAff (fun h => (A (f h)).coeff (v h)) ≤
            C*(S:ℝ)*∑ i, (w i:ℝ)^2*(1+∑ j, (F₀ i j).logHeight) := by

  classical
  let := D.finiteIndex
  dsimp only
  obtain ⟨B₀,hB₀,m,d,hd,B₁,hB₁,Q,hQD,hQC,hLaw,hTest,hSection⟩ :=
    exists_normalized_actualDyadicAuxiliarySection D (N := N) κ₀ r₀ D₀
  obtain ⟨hε,hR,hRay⟩ := exists_actualNativeRankRay D hn idx dimensions hDimPos β hβ
  let Uvar := Nat.card ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index))
  let C₀ := ∑ i, B₀ i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun i _ => hB₀ i
  obtain ⟨C,hC,hBudget⟩ := exists_nativeAuxiliary_linear_budget k n N Uvar m C₀ B₁ _ hC₀ hB₁ hR
  refine ⟨m,d,hd,C,hC,hε,Q,hLaw,?_⟩
  intro X _ e _ hG hDim hCap hFinite c U hU hAff F₀ hF hCone L _ _ _ _ _
  intro hPrime hPD Lp _ _ q₀ hq r multiple minimum hmultiple
  let w (i : Fin (n+1)) := 2^r i
  have hw (i : Fin (n+1)) : 0 < w i := by dsimp [w]; positivity
  obtain ⟨z₀,hSection⟩ := hSection X e hG idx c U hU hAff F₀ hF hCone L hPrime hPD Lp q₀ hq r
  obtain ⟨p,t,hp,hmult,hmin,ht,ht',hz₀,hr,hRatio⟩ := hRay X e hG hDim hCap hFinite w hw d multiple minimum hd hmultiple z₀
  have hst : t ≤ 2*(d*p) := ht'.trans (by omega)
  obtain ⟨F,iso,hClass,J₀,hJ₀,a,z,s₀,hCount,hs₀,hz,hNum,hHeight⟩ :=
    hSection p t hst hz₀ _ hr hRatio
  letI : Fintype J₀ := hJ₀
  let g (i : Fin n) :=
    (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫
      (D.embedding ≫ polynomialProjToFinLinear (k := k) idx)
  let D' (i : Fin n) := (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k (N+1) (d*p))
  let frame (a : Fin n → Fin (N+2)) := finTensorSection n D' ⊤ (fun i =>
    restrictedHomogeneousFormSection (g i) (projectiveCoordinatePower (d*p) (a i)))
  let E := weightedAuxiliaryExternalLine e w (d*p) t (D.embedding ≫ polynomialProjToFinLinear (k := k) idx)
  letI : (∏ᶜ X).left.Over B := ⟨(∏ᶜ X).hom⟩
  let mon a' : Γ(E.obj, ⊤) :=
    weightedAuxiliaryExternalMonomial (D.embedding ≫ polynomialProjToFinLinear (k := k) idx) e w (d*p) t a'
  obtain ⟨b,_,hSparse⟩ := exists_literalNumerator_from_normalizedBasis F (finTensorLine n D') E iso frame mon
    a z s₀ hNum
  have hCover : (⨆ i, (finTensorLine n D').obj.nonvanishingLocus (frame i)) = ⊤ :=
    nativeWeightedPlusFrame_cover g (d*p)
  let K (i : Fin (n+1)) := CommAlgCat.of k (L i)
  obtain ⟨χ,b',hχ,hBne,hAne,hCross,hOne,hADeg,hBDeg,hAffHeight⟩ :=
    exists_literalAuxiliaryFrameTransfer D m d Q hd hQD hLaw hTest X e idx c U hU hAff q₀ hq K r p t
      F iso hCover b z s₀ hs₀ hSparse hz
  let aDeg (i : Fin (n+1)) := weightedAuxiliaryMultidegree w (d*p) t i
  let bDeg (i : Fin (n+1)) := p * (adjacentFactorMultiplicity i * ((m+1)*(2*d*4^(r i))))
  let A (f : Fin n → Fin (N+2)) := literalAuxiliaryNumerator aDeg idx b z f
  let P (i : Fin n) (x : D.index) := Q (r i.succ) (r i.castSucc) true (b' i) (fun _ => x)
  let B' (f : Fin n → Fin (N+2)) := literalDyadicFrameSigma P p (fun i => idx (f i))
  refine ⟨d*p,t,Nat.mul_pos hd hp,?_,hmin,ht,ht',bDeg,A,B',χ,hχ,hBne,hAne,hCross,hOne,hADeg,hBDeg,?_,⟨p,b',rfl,fun _ => rfl⟩,?_⟩
  · exact dvd_mul_of_dvd_right hmult _
  · intro i
    dsimp only [bDeg,w]
    rw [← pow_mul]
    have he : (2:ℕ)^(r i * 2) = 4^r i := by rw [Nat.mul_comm, pow_mul]; rfl
    rw [he]
    calc p * (adjacentFactorMultiplicity i * ((m+1)*(2*d*4^r i))) ≤
        p * (2 * ((m+1)*(2*d*4^r i))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (adjacentFactorMultiplicity_le_two i))
      _ = 4*(m+1)*(d*p)*4^r i := by ring
  · intro H _ f v
    apply (hAffHeight f v).trans
    apply hHeight.trans
    have hc := nativeAuxiliary_basis_card_bounds a z _ hCount hz
    have hC₁ (i : Fin (n+1)) : B₀ i ≤ C₀ :=
      Finset.single_le_sum (f := B₀) (fun i _ => hB₀ i) (Finset.mem_univ _)
    have hC₂ (i : Fin (n+1)) : 1 ≤ 1 + ∑ j, (F₀ i j).logHeight :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => MvPolynomial.logHeight_nonneg _)
    have h := hBudget w d p t _ hd hp hc.1 hw
      (fun i => 1 + ∑ j, (F₀ i j).logHeight) B₀ hC₂ hC₁ hc.2
    have he (i : Fin (n+1)) : (w i)^2 = 4^r i := by
      dsimp only [w]
      rw [← pow_mul,Nat.mul_comm, pow_mul]
      rfl
    have he' (i : Fin (n+1)) : (w i:ℝ)^2 = (4:ℝ)^r i := by exact_mod_cast he i
    simp_rw [he,he'] at h
    change _ ≤ C*((d*p : ℕ) : ℝ)*∑ i, (w i:ℝ)^2*(1+∑ j, (F₀ i j).logHeight)
    rw [mul_comm C ((d*p : ℕ) : ℝ)]
    simp_rw [he']
    exact h

end GonalityDensity

#print axioms GonalityDensity.exists_uniform_actualLiteralAuxiliary
