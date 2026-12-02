import DensityMordellLangNativeDyadicAuxiliarySection
import DensityMordellLangActualAuxiliarySpanningData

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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The arithmetic projective model gives the genuine normalized
auxiliary section on the product once the intrinsic ranks have the
required ratio and the external multidegrees cross the Serre thresholds. -/
theorem exists_normalized_actualDyadicAuxiliarySection (D : AbelianProjectiveHeightData J)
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
    (e : ∀ i, X i ⟶ J.toOver) [∀ i, IsClosedImmersion (e i).left]
    (hG : ∀ i, GeometricallyIntegral (X i).hom)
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
      ∀ (_ : ⊤ ≤ q₀.left ⁻¹ᵁ W) (r : Fin (n+1) → ℕ),
      let w (i : Fin (n+1)) := 2^r i
      ∃ z₀ : Fin (n+1) → ℕ, ∀ p t : ℕ,
      let s := d*p
      t ≤ 2*s → (∀ i, z₀ i ≤ weightedAuxiliaryMultidegree w s t i) →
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

      let c₀ := LineBundleClass.pullback D.embedding (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1))
      let aux := LineBundleClass.pullback (weightedAbelianDifference e w).left
        (differenceTargetClass (n := n) c₀) ^ s / weightedFactorClass e w c₀ ^ t
      ∀ rankRatio : ℝ,
      0 < lineBundleSectionFinrank k aux →
      (Module.finrank k (I → Γ(E.obj, ⊤)) : ℝ) ≤ rankRatio * lineBundleSectionFinrank k aux →
      ∃ (F : InvertibleSheaf Y) (iso : F.obj ⊗ M.obj ≅ E.obj),
      LineBundleClass.mk F = aux ∧
      ∃ (J₀ : Type u) (_ : Fintype J₀) (a : J₀ ↪ I × A) (z : J₀ → k) (s₀ : Γ(F.obj, ⊤)),
        Nat.card J₀ = Module.finrank k (I → Γ(E.obj, ⊤)) ∧ s₀ ≠ 0 ∧ (∃ i, z i = 1) ∧
        externalAuxiliaryNumeratorTuple (k := k) F M E iso frame s₀ = ∑ i, z i • v (a i) ∧
        logHeightAff z ≤ siegelNumberFieldTerm k +
          rankRatio * ((Module.finrank ℚ k : ℝ)/2*Real.log (Module.finrank k (I → Γ(E.obj, ⊤))) + H) := by
  classical
  obtain ⟨B₀,hB₀,m,d,hd,B₁,hB₁,Q,hD,hCoeff,hLaw,hFrameTest,hSection⟩ :=
    exists_normalized_nativeDyadicAuxiliarySection D (N := N) κ₀ r₀ D₀
  refine ⟨B₀,hB₀,m,d,hd,B₁,hB₁,Q,hD,hCoeff,hLaw,hFrameTest,?_⟩
  intro X _ e _ hG idx c U hU hAff
  intro F₀ hF hR L _ _ _ _ _
  dsimp only
  intro hPrime hPD Lp _ _ q₀ hq r
  let w (i : Fin (n+1)) := 2^r i
  obtain ⟨z₀,hData⟩ := exists_actualAuxiliarySpanningData D X e hG idx w
  refine ⟨z₀,?_⟩
  intro p t hst hSpan rankRatio hr hRatio
  obtain ⟨F,iso,hClass,hCover,hMon⟩ := hData (d*p) t hst hSpan
  have hCover' :
      (⨆ a : nativeAuxFrameIndex.{u} n N, (finTensorLine n (fun i =>
          (InvertibleSheaf.pullback ((weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫
            (D.embedding ≫ polynomialProjToFinLinear (k := k) idx))).obj
            (projectiveTwistingLine k (N+1) (d*p)))).obj.nonvanishingLocus
          (finTensorSection n _ ⊤ (fun i =>
            restrictedHomogeneousFormSection _ (projectiveCoordinatePower (d*p) (a.down i))))) = ⊤ := by
    refine le_antisymm le_top ?_
    apply (le_of_eq hCover.symm).trans
    exact iSup_le fun a => le_iSup_of_le (⟨a⟩ : nativeAuxFrameIndex.{u} n N) le_rfl
  refine ⟨F,iso,hClass,?_⟩
  apply hSection X e idx c U hU hAff F₀ hF hR L hPrime hPD Lp q₀ hq r p t F iso hMon hCover' rankRatio
  · rw [hClass]
    exact hr
  · rw [hClass]
    exact hRatio

end GonalityDensity

#print axioms GonalityDensity.exists_normalized_actualDyadicAuxiliarySection
