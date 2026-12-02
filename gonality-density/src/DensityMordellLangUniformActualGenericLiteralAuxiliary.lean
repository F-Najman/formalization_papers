import DensityMordellLangUniformActualLiteralAuxiliary
import DensityMordellLangAffineChartGenericPoint

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Cube AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Finset Matrix Height Height.AdmissibleAbsValues MvPolynomial
open scoped BigOperators MonObj

namespace GonalityDensity
noncomputable section
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The selected projective component tuple has a literal bounded auxiliary
numerator and frame on a common prescribed degree ray. -/
theorem exists_uniform_actualLiteralAuxiliary_onGenericComponents (D : AbelianProjectiveHeightData J)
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
      ∀ (X : Fin (n+1) → Over B) [IsIntegral (∏ᶜ X).left] [∀ i, IsIntegral (X i).left]
    (e : ∀ i, X i ⟶ J.toOver) [∀ i, IsClosedImmersion (e i).left]
    (hG : ∀ i, GeometricallyIntegral (X i).hom)
    (hDim : ∀ i, topologicalKrullDim (X i).left = (dimensions i : WithBot ℕ∞))
    (hCap : ∀ i, HasFactorEulerDegreeBound (X i)
      (LineBundleClass.pullback (e i).left (LineBundleClass.pullback D.embedding
        (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1)))) (dimensions i) (β i))
    (hFinite : let f := (weightedAbelianDifference e (fun _ => 1)).left
      ∃ V : f.image.Opens, (V : Set f.image).Nonempty ∧ IsFinite (f.toImage ∣_ V) ∧ Surjective (f.toImage ∣_ V)),
    ∀ F₀ : ∀ i, κ₀ i → MvPolynomial D.index k,
      (∀ i j, ∃ d' ≤ D₀ i, (F₀ i j).IsHomogeneous d') →
      (∀ i, ringKrullDim (MvPolynomial D.index k ⧸ Ideal.span (Set.range (F₀ i))) = r₀ i) →
      let g (i : Fin (n+1)) := (e i).left ≫ D.embedding
      let prime (i : Fin (n+1)) := ((g i) (genericPoint (X i).left)).asHomogeneousIdeal.toIdeal
      (∀ i, Ideal.span (Set.range (F₀ i)) ≤ prime i) →
      (∀ i, ringKrullDim (MvPolynomial D.index k ⧸ prime i) = r₀ i) →
      ∀ (Lp : Type u) [Field Lp] [Algebra k Lp]
        (q₀ : Over.mk (Spec.algebraMap k Lp) ⟶ ∏ᶜ X),
      let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
      ∃ (c : Fin (n+1) → Fin (N+2)),
      let U (i : Fin (n+1)) := ((e i).left ≫ j) ⁻¹ᵁ standardFormChart (k := k) (c i)
      let Y := (∏ᶜ X).left
      letI : Y.Over B := ⟨(∏ᶜ X).hom⟩
      let W := finProductAffineBox (n+1) X U
      ∃ (hAff : ∀ i, IsAffineOpen (U i)), ∃ hU : ∀ i, U i =
        ((e i).left ≫ j) ⁻¹ᵁ standardFormChart (k := k) (c i),
      (⊤ ≤ q₀.left ⁻¹ᵁ W) ∧
      ∃ (L : Fin (n+1) → Type u) (fields : ∀ i, Field (L i)),
      letI := fields
      ∃ (algebras : ∀ i, Algebra k (L i)),
      letI := algebras
      ∃ (ρ₀ : ∀ i, Sec (X i).hom (U i) →ₐ[k] L i),
      (∀ i, Nonempty (L i ≃+* (X i).left.functionField)) ∧
      (∀ i, Function.Injective (ρ₀ i)) ∧
      IsDomain (finFieldTensor k (n+1) (fun i => CommAlgCat.of k (L i))) ∧
      ∃ (a : ∀ i, D.index → L i) (ha : ∀ i, a i ≠ 0),
      (∀ i, polynomialProjectivePointOver (k:=k) (a i) (ha i) (IsLocalRing.closedPoint (L i)) =
        (g i) (genericPoint (X i).left)) ∧
      (∀ i, a i (idx (c i)) ≠ 0) ∧
      (∀ i t, ρ₀ i (((e i).left ≫ j).appLE _ (U i) (hU i).le
        (homogeneousFormChartRatio (c i) (projectiveCoordinatePower 1 (idx.symm t)))) =
        a i t / a i (idx (c i))) ∧
      ∀ (r : Fin (n+1) → ℕ) (multiple minimum : ℕ) (_ : 0 < multiple),
      let w (i : Fin (n+1)) := 2^r i
      let K (i : Fin (n+1)) := CommAlgCat.of k (L i)
      let Xvars := Σ _ : Fin (n+1), D.index
      let I := Fin n → Fin (N+2)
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
  obtain ⟨m,d,hd,C,hC,hε,Q,hLaw,hAux⟩ :=
    exists_uniform_actualLiteralAuxiliary D κ₀ r₀ D₀ hn dimensions hDimPos β hβ idx
  refine ⟨m,d,hd,C,hC,hε,Q,hLaw,?_⟩
  intro X _ _ e he hG hDim hCap hFinite F₀ hF hR
  dsimp only
  intro hPrime hPD Lp _ _ q₀
  let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  obtain ⟨c,hAff,hW,hmem,hgen,hq⟩ := exists_actualProductFrameCharts_at_point D X e he idx q₀
  let U (i : Fin (n+1)) := ((e i).left ≫ j) ⁻¹ᵁ standardFormChart (k := k) (c i)
  let y := q₀.left (IsLocalRing.closedPoint Lp)
  haveI hU (i : Fin (n+1)) : Nonempty (U i) :=
    ⟨⟨(Pi.π X i).left y, (mem_finProductAffineBox_iff X U y).mp hmem i⟩⟩
  haveI domains (i : Fin (n+1)) : IsDomain (Sec (X i).hom (U i)) :=
    inferInstanceAs (IsDomain Γ((X i).left, U i))
  let L (i : Fin (n+1)) : Type u := FractionRing (Sec (X i).hom (U i))
  letI fields (i : Fin (n+1)) : Field (L i) :=
    inferInstanceAs (Field (FractionRing (Sec (X i).hom (U i))))
  letI charts (i : Fin (n+1)) : Algebra (Sec (X i).hom (U i)) (L i) :=
    inferInstanceAs (Algebra (Sec (X i).hom (U i)) (FractionRing (Sec (X i).hom (U i))))
  letI scalars (i : Fin (n+1)) : Algebra k (L i) :=
    inferInstanceAs (Algebra k (FractionRing (Sec (X i).hom (U i))))
  haveI towers (i : Fin (n+1)) : IsScalarTower k (Sec (X i).hom (U i)) (L i) :=
    inferInstanceAs (IsScalarTower k (Sec (X i).hom (U i)) (FractionRing (Sec (X i).hom (U i))))
  haveI fractions (i : Fin (n+1)) : IsFractionRing (Sec (X i).hom (U i)) (L i) :=
    inferInstanceAs (IsFractionRing (Sec (X i).hom (U i)) (FractionRing (Sec (X i).hom (U i))))
  have hFunction (i : Fin (n+1)) : Nonempty (L i ≃+* (X i).left.functionField) := by
    have := functionField_isFractionRing_of_isAffineOpen (X i).left (U i) (hAff i)
    exact ⟨(FractionRing.algEquiv (A := Γ((X i).left, U i)) (X i).left.functionField).toRingEquiv⟩
  let ρ (i : Fin (n+1)) := IsScalarTower.toAlgHom k (Sec (X i).hom (U i)) (L i)
  have hInjective (i : Fin (n+1)) : Function.Injective (ρ i) :=
    IsFractionRing.injective (Sec (X i).hom (U i)) (L i)
  let q (i : Fin (n+1)) := affineChartFieldPoint (hAff i) (ρ i).toRingHom
  let g (i : Fin (n+1)) := (e i).left ≫ D.embedding
  have hh (i : Fin (n+1)) :
      ((q i ≫ g i) (IsLocalRing.closedPoint (L i))).asHomogeneousIdeal.toIdeal =
        ((g i) (genericPoint (X i).left)).asHomogeneousIdeal.toIdeal := by
    have := hU i
    exact congrArg (fun z => (g i z).asHomogeneousIdeal.toIdeal)
      (affineChartFieldPoint_closedPoint_eq_generic (hAff i) (ρ i).toRingHom
        (hInjective i))
  have h1 (i : Fin (n+1)) :
      Ideal.span (Set.range (F₀ i)) ≤ ((q i ≫ g i) (IsLocalRing.closedPoint (L i))).asHomogeneousIdeal.toIdeal :=
    Eq.mpr (congrArg (Ideal.span (Set.range (F₀ i)) ≤ ·) (hh i)) (hPrime i)
  have h2 (i : Fin (n+1)) :
      ringKrullDim (MvPolynomial D.index k ⧸
        ((q i ≫ g i) (IsLocalRing.closedPoint (L i))).asHomogeneousIdeal.toIdeal) = r₀ i :=
    Eq.mpr (congrArg (fun p : Ideal (MvPolynomial D.index k) =>
      ringKrullDim (MvPolynomial D.index k ⧸ p) = (r₀ i : WithBot (WithTop ℕ))) (hh i)) (hPD i)
  choose a ha hEq hBase hRat using fun i =>
    exists_actualFactorChartCoordinateModel D (X i) (e i) idx (c i) (U i) rfl (hAff i) (ρ i)
  have hPoint (i : Fin (n+1)) :
      polynomialProjectivePointOver (k:=k) (a i) (ha i) (IsLocalRing.closedPoint (L i)) =
        g i (genericPoint (X i).left) := by
    rw [← hEq i]
    have := hU i
    exact congrArg (g i) (affineChartFieldPoint_closedPoint_eq_generic (hAff i)
      (ρ i).toRingHom (hInjective i))
  have hDomain : IsDomain (finFieldTensor k (n+1) (fun i => CommAlgCat.of k (L i))) :=
    isDomain_finFieldTensor_affineBox_factorFraction (n+1) X U hAff ⟨⟨y,hmem⟩⟩
      (fun i => CommAlgCat.of k (L i))
  refine ⟨c,hAff,(fun _ => rfl),hq,L,fields,scalars,ρ,
    hFunction,hInjective,hDomain,a,ha,hPoint,hBase,?_,?_⟩
  · intro i t
    simpa only [Equiv.apply_symm_apply] using hRat i (idx.symm t)
  exact hAux X e hG hDim hCap hFinite c U (fun _ => rfl) hAff F₀ hF hR L h1 h2 Lp q₀ hq

end
end GonalityDensity

#print axioms GonalityDensity.exists_uniform_actualLiteralAuxiliary_onGenericComponents
