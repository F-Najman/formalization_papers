import DensityMordellLangActualFrameFieldValues
import DensityMordellLangWeightedSumPointOver

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Cube
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped BigOperators MonObj

namespace GonalityDensity
universe u

variable {k : Type u} [Field k] [NumberField k] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

/-- Exact generic compatibility test for a fixed choice of bounded laws. -/
abbrev ActualDyadicFrameTest (D : AbelianProjectiveHeightData J) (m d : ℕ)
    (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
      MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k) : Prop :=
  ∀ {n N : ℕ} (X : Fin (n+1) → Over B) [IsIntegral (∏ᶜ X).left]
    (e : ∀ i, X i ⟶ J.toOver) (r : Fin (n+1) → ℕ)
    (idx : Fin (N+1) ≃ D.index) (c : Fin (n+1) → Fin (N+1))
    (U : ∀ i, (X i).left.Opens)
    (K : Fin (n+1) → CommAlgCat.{u} k)
    [∀ i, Algebra (Sec (X i).hom (U i)) (K i)]
    [∀ i, IsScalarTower k (Sec (X i).hom (U i)) (K i)]
    [∀ i, IsFractionRing (Sec (X i).hom (U i)) (K i)],
  let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  let Y := (∏ᶜ X).left
  let W := finProductAffineBox (n+1) X U
  let A := finFieldTensor k (n+1) K
  let w (i : Fin (n+1)) := 2^r i
  let g (i : Fin n) :=
    (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫ j
  let x (i : Fin (n+1)) := (e i).left ≫ j
  ∀ (hU : ∀ i, U i = (x i) ⁻¹ᵁ standardFormChart (k := k) (c i))
    (_ : ∀ i, IsAffineOpen (U i)) (_ : IsAffineOpen W) (_ : Nonempty W)
    (ρ : Sec (∏ᶜ X).hom W →ₐ[k] A) (_ : Function.Injective ρ)
    (_ : ∀ i a, ρ (pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
      (finProductAffineBox_le X U i) a) = finFieldTensorInclude k (n+1) K i
        (algebraMap (Sec (X i).hom (U i)) (K i) a))
    (b : Γ(Y,W)) (_ : b ≠ 0) (v : Fin n → Fin (N+1))
    (hv : ∀ i, Y.basicOpen b ≤ (g i) ⁻¹ᵁ standardFormChart (k := k) (v i))
    (p l : ℕ) (C : (Fin n → Fin (N+1)) → Γ(Y,W)),
  (∀ a, let res := (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
    res (C a) = (∏ i, (g i).appLE _ _ (hv i) (homogeneousFormChartRatio (v i)
      (projectiveCoordinatePower (d*p) (a i)))) * (res b)^l) →
  let V (i : Fin (n+1)) (h : D.index) : A := finFieldTensorInclude k (n+1) K i
    (algebraMap (Sec (X i).hom (U i)) (K i)
      ((x i).appLE _ _ ((hU i).le) (homogeneousFormChartRatio (c i)
        (projectiveCoordinatePower 1 (idx.symm h)))))
  let evaluate (i : Fin n) (z : D.index × D.index × D.index) (j : Fin (N+1)) : A :=
    MvPolynomial.aeval (Sum.elim
      (fun ξ : Fin (m+1) → D.index => ∏ t, V i.succ (ξ t))
      (fun ξ : Fin (m+1) → D.index => ∏ t, V i.castSucc (ξ t)))
      (Q (r i.succ) (r i.castSucc) true z (fun _ => idx j))
  let test (z : Fin n → D.index × D.index × D.index) :=
    let P (a : Fin n → Fin (N+1)) : A := ∏ i, (evaluate i (z i) (a i))^p
    ∀ a : (Fin n → Fin (N+1)) → A,
      (∀ i j, a i * ρ (C j) = a j * ρ (C i)) ↔
        ∀ i j, a i * P j = a j * P i
  (∀ z, (∀ i, ∃ j, evaluate i (z i) j ≠ 0) → test z) ∧
    ∃ z, (∀ i, ∃ j, evaluate i (z i) j ≠ 0) ∧ test z

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Fixed bounded dyadic laws compute the geometric compatibility
cross-products in the actual tensor of factor fraction fields. The
cleared frame value from any common adjacent-sum chart can be replaced
by the product of the selected pure-coordinate slices of these laws. -/
theorem exists_actualDyadicFrameTest (D : AbelianProjectiveHeightData J) :
    ∃ m d : ℕ, 0 < d ∧
      ∃ (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
          MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k) (B₀ : ℝ),
        0 ≤ B₀ ∧
        (∀ r s op b t, (Q r s op b t).IsWeightedHomogeneous
          (Sum.elim (fun _ => 1) (fun _ => 0)) ((2*d)*4^r) ∧ (Q r s op b t).IsWeightedHomogeneous
          (Sum.elim (fun _ => 0) (fun _ => 1)) ((2*d)*4^s)) ∧
        (∀ (r s : ℕ) {I : Type u} [Finite I] (op : I → Bool) (b : I → D.index × D.index × D.index)
          (t : I → (Fin d → D.index)) (a : I → ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) →₀ ℕ),
          Height.logHeightAff (fun j => (Q r s (op j) (b j) (t j)).coeff (a j)) ≤ B₀*((4:ℝ)^r+4^s)) ∧
        DyadicFrameTensorEvaluation D m d Q ∧
        ActualDyadicFrameTest D m d Q := by
  classical
  obtain ⟨m,d,hd,Q,B₀,hB,hDeg,hHeight,hLaw⟩ := exists_dyadicFrameTensorEvaluation D
  refine ⟨m,d,hd,Q,B₀,hB,hDeg,hHeight,hLaw,?_⟩
  intro n N X _ e r idx c U K _ _ _
  dsimp only
  intro hU hAff hW hne ρ hρ hPres b hb v hv p l C hC
  let Y := (∏ᶜ X).left
  let W := finProductAffineBox (n+1) X U
  let A := finFieldTensor k (n+1) K
  let j := D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  let w (i : Fin (n+1)) := 2^r i
  let g (i : Fin n) :=
    (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫ j
  let x (i : Fin (n+1)) := (e i).left ≫ j
  let V (i : Fin (n+1)) (h : D.index) : A := finFieldTensorInclude k (n+1) K i
    (algebraMap (Sec (X i).hom (U i)) (K i)
      ((x i).appLE _ _ ((hU i).le) (homogeneousFormChartRatio (c i)
        (projectiveCoordinatePower 1 (idx.symm h)))))
  have : IsDomain A := isDomain_finFieldTensor_affineBox_factorFraction (n+1) X U hAff hne K
  let L := FractionRing A
  let φ : A →ₐ[k] L := IsScalarTower.toAlgHom k A L
  have hφ : Function.Injective φ := IsFractionRing.injective A L
  let f := φ.comp ρ
  let q := affineChartFieldPoint hW f.toRingHom
  let q₀ : Over.mk (Spec.algebraMap k L) ⟶ ∏ᶜ X :=
    Over.homMk q (affineChartFieldPoint_overBase hW (∏ᶜ X).hom f)
  let T := Additive (Over.mk (Spec.algebraMap k L) ⟶ J.toOver)
  have he (point : T) : point.toMul.left ≫ D.embedding ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule D.index k) = Spec.algebraMap k L := by
    rw [D.overBase]
    exact Over.w point.toMul
  have hCoordinates (point : T) := exists_polynomialProjectivePointOver_of_hom
    (point.toMul.left ≫ D.embedding) (by rw [Category.assoc]; exact he point)
  choose a ha hrep using hCoordinates
  have hrep' (pt : T) := (hrep pt).symm
  let pt (i : Fin (n+1)) : T := Additive.ofMul (q₀ ≫ Pi.π X i ≫ e i)
  have hf (i : Fin (n+1)) :
      q ≫ (Pi.π X i).left ≫ x i =
        polynomialProjectivePointOver (k := k) (a (pt i)) (ha (pt i)) ≫
          polynomialProjToFinLinear (k := k) idx := by
    rw [hrep (pt i)]
    change q ≫ (Pi.π X i).left ≫ x i = ((q₀ ≫ Pi.π X i ≫ e i).left ≫ D.embedding) ≫ _
    simp only [Over.comp_left, x, j, Category.assoc]
    rfl
  have hU' (i : Fin (n+1)) :
      W ≤ ((Pi.π X i).left ≫ x i) ⁻¹ᵁ standardFormChart (k := k) (c i) := by
    rw [Scheme.Hom.comp_preimage, ← hU i]
    exact finProductAffineBox_le X U i
  have hIn (i : Fin (n+1)) (j' : Fin (N+1)) := affineChartFieldPoint_eval_projectiveRatio
    hW f.toRingHom ((Pi.π X i).left ≫ x i) idx (c i) j' (hU' i) 1
    (a (pt i)) (ha (pt i)) (hf i)
  have hV (i : Fin (n+1)) (t : D.index) :
      φ (V i t) = (a (pt i) (idx (c i)))⁻¹ * a (pt i) t := by
    let j' := idx.symm t
    let H := homogeneousFormChartRatio (k := k) (c i) (projectiveCoordinatePower 1 j')
    have hcomp := Scheme.Hom.appLE_comp_appLE (Pi.π X i).left (x i) _ (U i) W (hU i).le
      (finProductAffineBox_le X U i)
    have hP := hPres i ((x i).appLE _ _ (hU i).le H)
    have hEval := (hIn i j').2
    rw [← hcomp] at hEval
    change φ (ρ (pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
      (finProductAffineBox_le X U i) ((x i).appLE _ _ (hU i).le H))) = _ at hEval
    rw [hP] at hEval
    change φ (V i t) = _ at hEval
    rw [pow_one, pow_one, div_eq_mul_inv] at hEval
    rw [idx.apply_symm_apply] at hEval
    exact hEval.trans (mul_comm _ _)
  have hh := hLaw φ a ha hrep' pt r V
    (fun i => (a (pt i) (idx (c i)))⁻¹) (fun i => inv_ne_zero (hIn i (c i)).1) hV
  let plus (i : Fin n) := (2^r i.succ : ℕ) • pt i.succ + (2^r i.castSucc : ℕ) • pt i.castSucc
  have hPlus (i : Fin n) : q ≫ g i =
      polynomialProjectivePointOver (k := k) (a (plus i)) (ha (plus i)) ≫
        polynomialProjToFinLinear (k := k) idx := by
    have hh := pointOver_comp_weightedAbelianSum_projection e w q₀ i
    have hj := congrArg (fun q' => q'.left ≫ j) hh
    change q ≫ g i = (plus i).toMul.left ≫ j at hj
    rw [hrep (plus i)]
    conv at hj =>
      rhs
      dsimp only [j]
      rw [← Category.assoc]
    exact hj
  have hb' : f b ≠ 0 := fun h => hb ((hφ.comp hρ) (h.trans (map_zero f).symm))
  obtain ⟨hN,hChart⟩ := affineChartFieldPoint_clearedFrameValue hW f.toRingHom b hb'
    g idx v hv (fun i => a (plus i)) (fun i => ha (plus i)) hPlus C hC
  constructor
  · intro z hz num
    have hh' (i : Fin n) := hh.1 i (z i)
    choose c' hChosen using hh'
    have hc' (i : Fin n) : c' i ≠ 0 := by
      obtain ⟨j',hj'⟩ := hz i
      intro hzero
      apply hj'
      apply hφ
      rw [map_zero, hChosen i (idx j'), hzero, zero_mul]
    exact tensorFrame_crossProducts_iff_of_adjacent_values φ.toRingHom hφ d p _
      (fun i j' => a (plus i) (idx j')) v c' hc' hN
      (fun i j' => hChosen i (idx j')) (fun i => ρ (C i)) num ((f b)^l)
      (pow_ne_zero _ hb') hChart
  · obtain ⟨z,c',hc',hChosen⟩ := hh.2
    refine ⟨z, fun i => ⟨v i, ?_⟩, fun num => ?_⟩
    · intro hz
      have hh := hChosen i (idx (v i))
      have hzero := (congrArg φ hz).trans (map_zero φ)
      exact (mul_ne_zero (hc' i) (pow_ne_zero _ (hN i))) (hh.symm.trans hzero)
    · exact tensorFrame_crossProducts_iff_of_adjacent_values φ.toRingHom hφ d p _
        (fun i j' => a (plus i) (idx j')) v c' hc' hN
        (fun i j' => hChosen i (idx j')) (fun i => ρ (C i)) num ((f b)^l)
        (pow_ne_zero _ hb') hChart

end GonalityDensity

#print axioms GonalityDensity.exists_actualDyadicFrameTest
