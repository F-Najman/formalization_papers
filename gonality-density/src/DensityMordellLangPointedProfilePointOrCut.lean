import DensityMordellLangPointedFactorFamilyGeometry
import DensityMordellLangSelectedBadFactorCut
import DensityMordellLangLiteralSelectedHeightOrCut
import DensityMordellLangIntegralProducts

/-! # A genuine uniform pointed step on a positive-dimensional profile -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory MonObj MvPolynomial Finset Height
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "S" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over S)

set_option backward.isDefEq.respectTransparency false in
set_option Elab.async false in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Uniform arithmetic constants for a positive-dimensional state profile.
The bad charts already give a proper equation through the original point.
The good normalization charts use the genuine dyadic auxiliary section. -/
theorem exists_point_or_cut_for_positive_pointed_profile
    (D : AbelianProjectiveHeightData J) [Fintype D.index] [DecidableEq D.index]
    {n N : ℕ} (idx : Fin (N+2) ≃ D.index) (hn : 0 < n)
    (dimensions codim numberCuts degreeCap cap : Fin (n+1) → ℕ)
    (hPos : ∀ i, 0 < dimensions i)
    (hShape : ∀ i, codim i + (dimensions i + 1) = Fintype.card D.index) :
    ∃ (gap cutDegree : ℕ) (A B : ℝ), 0 < A ∧ 0 < B ∧ 1 ≤ gap ∧
    ∀ (Ambient : Over S) (e : Ambient ⟶ J.toOver) [IsClosedImmersion e.left],
      let emb := e.left ≫ D.embedding
      ∀ (p : U ⟶ ∏ᶜ fun _ : Fin (n+1) => Ambient),
      let x (i : Fin (n+1)) : U ⟶ Ambient := p ≫ Pi.π (fun _ : Fin (n+1) => Ambient) i
      ∀ (v : ∀ i, PointedProjectiveFactor idx Ambient emb (x i).left),
      (∀ i, (v i).dim = dimensions i) →
      (∀ i, (v i).codim = codim i) →
      (∀ i, (v i).m = numberCuts i) →
      (∀ i, (v i).degreeCap ≤ degreeCap i) →
      (∀ i, (v i).cap ≤ cap i) →
      let f := (weightedAbelianDifference (fun i => (v i).incl ≫ e) (fun _ => 1)).left
      (∃ V : f.image.Opens, (V : Set f.image).Nonempty ∧ IsFinite (f.toImage ∣_ V) ∧ Surjective (f.toImage ∣_ V)) →
      ∀ (r : Fin (n+1) → ℕ),
      let a (i : Fin (n+1)) : ℕ := 2^r i
      (∀ i : Fin n, (gap : ℝ) ≤ (a i.castSucc : ℝ)/a i.succ) →
      let H := ∑ i, (a i : ℝ)^2*(1+∑ j, ((v i).equations j).logHeight)
      let Δ := rationalAbelianProductHeight D.pointHeight (p ≫ weightedAbelianDifference (fun _ => e) a)
      (∃ i, (a i : ℝ)^2*D.pointHeight (x i ≫ e) ≤ A*Δ+B*H) ∨
      (∃ (i : Fin (n+1)) (t : ℕ) (Q : MvPolynomial D.index k),
        0 < t ∧ t ≤ cutDegree ∧ Q.IsHomogeneous t ∧ Q ∉ (v i).p.asHomogeneousIdeal ∧
        Q ∈ (emb ((x i).left (IsLocalRing.closedPoint k))).asHomogeneousIdeal ∧
        (a i : ℝ)^2*Q.logHeight ≤ B*H) := by
  classical
  letI : Nonempty D.index := ⟨idx 0⟩
  letI : IsClosedImmersion D.embedding := D.closedEmbedding
  let κ₀ (i : Fin (n+1)) := ULift.{u} (Fin (numberCuts i))
  let r₀ (i : Fin (n+1)) := dimensions i + 1
  let β (i : Fin (n+1)) : ℝ := cap i
  have hβ (i : Fin (n+1)) : 0 ≤ β i := Nat.cast_nonneg _
  have hDimPos : 0 < ∑ i, dimensions i :=
    (hPos 0).trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _))
  let dTot := ∑ i, dimensions i
  let ε₀ := min 1 (1/(4*(dTot.factorial:ℝ)*((dTot:ℝ)*((2:ℝ)^dTot * ∏ i, β i)*2^(dTot-1)+1)))
  have hε₀ : 0 < ε₀ := by
    dsimp only [ε₀]
    exact lt_min (by norm_num) (by positivity)
  obtain ⟨Bjet,Lframe,Cjet,hCjet,hSelect⟩ :=
    exists_uniform_selectedFactor_family (k := k) (α := D.index) κ₀ dimensions codim degreeCap hShape
  obtain ⟨Kgood,hKg,gap,hGap,hGoodCut⟩ :=
    exists_uniform_literalAuxiliary_selectedHeightOrCut D κ₀ r₀ degreeCap hn dimensions hDimPos
      dimensions Bjet Lframe Cjet hCjet β hβ idx
  let Kbad : ℝ := (∑ i, Cjet i) + (Finset.univ.sup (fun i => Bjet i+1) : ℕ)
  have hKb : 0 ≤ Kbad := add_nonneg (Finset.sum_nonneg fun i _ => hCjet i) (Nat.cast_nonneg _)
  have hKbB (i : Fin (n+1)) : (Bjet i : ℝ)+1 ≤ Kbad := by
    have hh : Bjet i+1 ≤ Finset.univ.sup (fun i => Bjet i+1) := Finset.le_sup (f := fun i => Bjet i+1) (Finset.mem_univ i)
    have hh' : (Bjet i : ℝ)+1 ≤ (Finset.univ.sup (fun i => Bjet i+1) : ℕ) := by exact_mod_cast hh
    exact hh'.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hCjet i))
  have hKbC (i : Fin (n+1)) : Cjet i ≤ Kbad :=
    (Finset.single_le_sum (fun i _ => hCjet i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  let K := max Kgood Kbad
  have hK : 0 < K := hKg.trans_le (le_max_left _ _)
  refine ⟨gap,⌈K⌉₊,2/(ε₀/2),K,div_pos (by norm_num) (div_pos hε₀ (by norm_num)),hK,hGap,?_⟩
  intro Ambient e he emb p x v hvDim hvCod hvNum hvDegree hvCap f hfFinite r a hratio H Δ
  let Y (i : Fin (n+1)) := (v i).Y
  let j (i : Fin (n+1)) : Y i ⟶ J.toOver := (v i).incl ≫ e
  letI : ∀ i, IsIntegral (Y i).left := fun i => (v i).integral
  letI : ∀ i, IsClosedImmersion (j i).left := fun i =>
    haveI : IsClosedImmersion (v i).incl.left := (v i).closed
    inferInstanceAs (IsClosedImmersion ((v i).incl.left ≫ e.left))
  have hEmb : emb ≫ Proj.toSpecCoeff (homogeneousSubmodule D.index k) = Ambient.hom := by
    dsimp only [emb]
    rw [Category.assoc,D.overBase,Over.w]
  let F (i : Fin (n+1)) (t : κ₀ i) := (v i).equations ((finCongr (hvNum i).symm) t.down)
  let prime (i : Fin (n+1)) : ProjectiveSpectrum (homogeneousSubmodule D.index k) :=
    ((j i).left ≫ D.embedding) (genericPoint (Y i).left)
  let II (i : Fin (n+1)) := (prime i).asHomogeneousIdeal
  have hII (i : Fin (n+1)) : II i = (v i).p.asHomogeneousIdeal := by
    dsimp only [II,prime]
    rw [show (j i).left ≫ D.embedding = (v i).incl.left ≫ emb by simp [j,emb,Category.assoc],
      (v i).projectiveGeneric_eq]
  letI : ∀ i, (II i).toIdeal.IsPrime := fun i =>
    (((j i).left ≫ D.embedding) (genericPoint (Y i).left) :
      ProjectiveSpectrum (homogeneousSubmodule D.index k)).isPrime
  have hRange (i : Fin (n+1)) : Set.range (F i) = Set.range (v i).equations := by
    let eqv : κ₀ i ≃ Fin (v i).m := Equiv.ulift.trans (finCongr (hvNum i).symm)
    change Set.range ((v i).equations ∘ eqv) = _
    rw [Set.range_comp,eqv.range_eq_univ,Set.image_univ]
  have hHeight (i : Fin (n+1)) : (∑ t, (F i t).logHeight) = ∑ t, ((v i).equations t).logHeight :=
    Fintype.sum_equiv (Equiv.ulift.trans (finCongr (hvNum i).symm)) _ _ (fun _ => rfl)
  have hF (i : Fin (n+1)) (t : κ₀ i) : ∃ d' ≤ degreeCap i, (F i t).IsHomogeneous d' :=
    ((v i).degree_le _).imp (fun _ ht => ⟨ht.1.trans (hvDegree i),ht.2⟩)
  have hPure (i : Fin (n+1)) (q : Ideal (MvPolynomial D.index k))
      (hq : q ∈ (Ideal.span (Set.range (F i))).minimalPrimes) : q.height = codim i := by
    rw [hRange] at hq
    simpa [hvCod i] using (v i).pure_height q hq
  have hMin (i : Fin (n+1)) : (II i).toIdeal ∈ (Ideal.span (Set.range (F i))).minimalPrimes := by
    rw [hII,hRange]
    exact (v i).minimal
  let q : U ⟶ ∏ᶜ Y := Pi.lift (fun i => (v i).rationalLift)
  have hQfactor (i : Fin (n+1)) : q ≫ Pi.π Y i ≫ j i = x i ≫ e := by
    dsimp only [q,j]
    rw [Pi.lift_comp_π_assoc,← Category.assoc,(v i).rationalLift_comp_incl]
  let pnt (i : Fin (n+1)) := Additive.ofMul (q ≫ Pi.π Y i ≫ j i)
  let z (i : Fin (n+1)) := D.coordinates (pnt i)
  have hz (i : Fin (n+1)) : z i ≠ 0 := D.coordinates_nonzero _
  have hRep (i : Fin (n+1)) : polynomialProjectivePointOver (k := k) (z i) (hz i) = (x i).left ≫ emb := by
    rw [polynomialProjectivePointOver_self,D.representsPoint]
    simp [pnt,hQfactor,emb,Category.assoc]
  have hVan (i : Fin (n+1)) : ∀ P ∈ (II i).toIdeal, eval (z i) P = 0 := by
    rw [hII]
    exact (v i).coneEvaluation_vanishing (z i) (hz i) (hRep i)
  have hF₀ (i : Fin (n+1)) : 0 ≤ ∑ t, (F i t).logHeight :=
    Finset.sum_nonneg fun t _ => MvPolynomial.logHeight_nonneg _
  have ha (i : Fin (n+1)) : 0 < a i := pow_pos (by decide) _
  let H₀ := ∑ i, (a i : ℝ)^2*(1+∑ t, (F i t).logHeight)
  have hH₀ : H₀ = H := by simp only [H₀,H,hHeight]
  have hH : 0 ≤ H₀ := Finset.sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (by linarith only [hF₀ i])
  have hCut (i : Fin (n+1)) (P : MvPolynomial D.index k) (hP : P.IsHomogeneous P.totalDegree)
      (hnP : P ∉ (II i).toIdeal) (hZero : aeval (z i) P = 0) (hdP : 0 < P.totalDegree)
      (hDP : (P.totalDegree : ℝ) ≤ K) (hPH : (a i : ℝ)^2*P.logHeight ≤ K*H₀) :
      ∃ (i : Fin (n+1)) (t : ℕ) (Q : MvPolynomial D.index k),
        0 < t ∧ t ≤ ⌈K⌉₊ ∧ Q.IsHomogeneous t ∧ Q ∉ (v i).p.asHomogeneousIdeal ∧
        Q ∈ (emb ((x i).left (IsLocalRing.closedPoint k))).asHomogeneousIdeal ∧
        (a i : ℝ)^2*Q.logHeight ≤ K*H := by
    have hn' : P ∉ (v i).p.asHomogeneousIdeal := by rwa [hII] at hnP
    have hdeg : P.totalDegree ≤ ⌈K⌉₊ :=
      Nat.cast_le.mp (hDP.trans (Nat.le_ceil K))
    exact ⟨i,P.totalDegree,P,hdP,hdeg,hP,hn',
      (v i).cut_mem_retained_rational_point (z i) (hz i) (hRep i) hP hZero,hH₀ ▸ hPH⟩
  rcases hSelect F hF hPure II hMin z hVan (fun i => Function.ne_iff.mp (hz i)) with hBad | hGood
  · obtain ⟨i,P,hP,hnP,hZ,hdP,hDP,hPH⟩ :=
      exists_weighted_cut_of_selectedFactorBad II z Bjet Cjet (fun i => ∑ t, (F i t).logHeight)
        hF₀ a Kbad hKb hKbB hKbC hBad
    exact Or.inr (hCut i P hP hnP hZ hdP (hDP.trans (le_max_right _ _))
      (hPH.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hH)))
  · have hGI (i : Fin (n+1)) : GeometricallyIntegral (Y i).hom := by
      obtain ⟨iso⟩ := (v i).exists_canonical_over_iso hEmb
      have hh := (hGood i).1
      rw [hII] at hh
      rw [← Over.w iso.hom]
      exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral iso.hom.left _).mpr hh
    have hLT (i : Fin (n+1)) : LocallyOfFiniteType (Y i).hom := by
      rw [← Over.w (j i)]
      infer_instance
    letI : GeometricallyIntegral (∏ᶜ Y).hom :=
      geometricallyIntegral_finite_product_of_field Y hGI (fun i => (LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr (hLT i))
    letI : IsIntegral (∏ᶜ Y).left := GeometricallyIntegral.isIntegral_of_subsingleton (∏ᶜ Y).hom
    have hDim (i : Fin (n+1)) : topologicalKrullDim (Y i).left = (dimensions i : WithBot ℕ∞) :=
      (v i).dimension.trans (by rw [hvDim])
    have hCap (i : Fin (n+1)) :
        HasFactorEulerDegreeBound (Y i) (LineBundleClass.pullback (j i).left
          (LineBundleClass.pullback D.embedding (LineBundleClass.mk (polynomialProjectiveTwist k D.index 1))))
          (dimensions i) (β i) := by
      rw [← hvDim i]
      exact (v i).eulerDegreeBound D idx Ambient e (x i) (cap i) (hvCap i)
    have hCone (i : Fin (n+1)) :
        ringKrullDim (MvPolynomial D.index k ⧸ Ideal.span (Set.range (F i))) = r₀ i ∧
        Ideal.span (Set.range (F i)) ≤ (II i).toIdeal ∧
        ringKrullDim (MvPolynomial D.index k ⧸ (II i).toIdeal) = r₀ i := by
      rw [hRange]
      dsimp only [r₀]
      rw [← hvDim i]
      exact (v i).auxiliary_cone_shape
    have hAuxResult := hGoodCut Y j hGI hDim hCap hfFinite F hF
      (fun i => (hCone i).1) (fun i => (hCone i).2.1) (fun i => (hCone i).2.2)
      q hVan hGood r hratio
    have hLift := weightedAbelianDifference_pointedFactor_rationalLift D idx Ambient e x v a
    change q ≫ weightedAbelianDifference j a = Pi.lift x ≫ weightedAbelianDifference (fun _ => e) a at hLift
    have hprod : Pi.lift x = p := by
      apply Limits.Pi.hom_ext
      intro i
      exact Pi.lift_comp_π _ _
    dsimp only at hAuxResult
    rw [hLift,hprod] at hAuxResult
    rcases hAuxResult with ⟨i,hi⟩ | ⟨i,P,hP,hnP,hZero,hdP,hDP,hPH⟩
    · refine Or.inl ⟨i,?_⟩
      change (a i : ℝ)^2*D.pointHeight (q ≫ Pi.π Y i ≫ j i) ≤ (2/(ε₀/2))*Δ+Kgood*H₀ at hi
      rw [hQfactor] at hi
      apply hi.trans
      rw [← hH₀]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left Kgood Kbad) hH) _
    · exact Or.inr (hCut i P hP hnP hZero hdP (hDP.trans (le_max_left _ _))
        (hPH.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH)))

#print axioms exists_point_or_cut_for_positive_pointed_profile

end GonalityDensity
