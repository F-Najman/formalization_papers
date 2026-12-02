import DensityMordellLangActualFrameFieldValues
import DensityMordellLangDyadicFrameNonzeroSpecialization

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Cube TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped BigOperators MonObj

namespace GonalityDensity
universe u

variable {k L : Type u} [Field k] [NumberField k] [Field L] [Algebra k L] {J : AbelianVariety k}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- At a prescribed extension-valued point on the fixed product chart,
the same original coordinate functions used by the bounded frame laws
give the point's projective coordinates up to one scalar per factor. -/
theorem exists_actualFramePointChart_values (D : AbelianProjectiveHeightData J)
    {n N : ℕ} (X : Fin (n+1) → Over B) (e : ∀ i, X i ⟶ J.toOver)
    (idx : Fin (N+1) ≃ D.index) (c : Fin (n+1) → Fin (N+1))
    (U : ∀ i, (X i).left.Opens)
    (hU : ∀ i, U i = ((e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx)
      ⁻¹ᵁ standardFormChart (k := k) (c i))
    (hW : IsAffineOpen (finProductAffineBox (n+1) X U))
    (q₀ : Over.mk (Spec.algebraMap k L) ⟶ ∏ᶜ X)
    (hq : ⊤ ≤ q₀.left ⁻¹ᵁ finProductAffineBox (n+1) X U) :
    let T := Additive (Over.mk (Spec.algebraMap k L) ⟶ J.toOver)
    let pt (i : Fin (n+1)) : T := Additive.ofMul (q₀ ≫ Pi.π X i ≫ e i)
    let W := finProductAffineBox (n+1) X U
    let x (i : Fin (n+1)) := (e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx
    let V (i : Fin (n+1)) (h : D.index) : Sec (∏ᶜ X).hom W :=
      pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i)) (finProductAffineBox_le X U i)
        ((x i).appLE _ _ ((hU i).le) (homogeneousFormChartRatio (c i)
          (projectiveCoordinatePower 1 (idx.symm h))))
    ∃ (χ : Sec (∏ᶜ X).hom W →ₐ[k] L) (v : T → D.index → L) (hv : ∀ x, v x ≠ 0),
      affineChartFieldPoint hW χ.toRingHom = q₀.left ∧
      (∀ a, (Additive.toMul a).left ≫ D.embedding =
        polynomialProjectivePointOver (k := k) (v a) (hv a)) ∧
      (∀ i, v (pt i) (idx (c i)) ≠ 0) ∧
      ∀ i j, χ (V i j) = (v (pt i) (idx (c i)))⁻¹ * v (pt i) j := by
  let T := Additive (Over.mk (Spec.algebraMap k L) ⟶ J.toOver)
  let W := finProductAffineBox (n+1) X U
  let x (i : Fin (n+1)) := (e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  let pt (i : Fin (n+1)) : T := Additive.ofMul (q₀ ≫ Pi.π X i ≫ e i)
  have he (point : T) : point.toMul.left ≫ D.embedding ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule D.index k) = Spec.algebraMap k L := by
    rw [D.overBase]
    exact Over.w point.toMul
  obtain ⟨χ,hχ⟩ := exists_affineChartFieldPoint_eq hW (∏ᶜ X).hom q₀.left (Over.w q₀) hq
  have hCoordinates (point : T) := exists_polynomialProjectivePointOver_of_hom
    (point.toMul.left ≫ D.embedding) (by rw [Category.assoc]; exact he point)
  choose a ha hrep using hCoordinates
  have hf (i : Fin (n+1)) :
      affineChartFieldPoint hW χ.toRingHom ≫ (Pi.π X i).left ≫ x i =
        polynomialProjectivePointOver (k := k) (a (pt i)) (ha (pt i)) ≫
          polynomialProjToFinLinear (k := k) idx := by
    rw [hχ,hrep (pt i)]
    change q₀.left ≫ (Pi.π X i).left ≫ x i = ((q₀ ≫ Pi.π X i ≫ e i).left ≫ D.embedding) ≫ _
    simp only [Over.comp_left, x, Category.assoc]
  have hU' (i : Fin (n+1)) :
      W ≤ ((Pi.π X i).left ≫ x i) ⁻¹ᵁ standardFormChart (k := k) (c i) := by
    rw [Scheme.Hom.comp_preimage, ← hU i]
    exact finProductAffineBox_le X U i
  have hIn (i : Fin (n+1)) (j : Fin (N+1)) := affineChartFieldPoint_eval_projectiveRatio
    hW χ.toRingHom ((Pi.π X i).left ≫ x i) idx (c i) j (hU' i) 1
    (a (pt i)) (ha (pt i)) (hf i)
  refine ⟨χ,a,ha,hχ,fun p => (hrep p).symm,fun i => (hIn i (c i)).1,?_⟩
  intro i t
  let j := idx.symm t
  have hcomp := Scheme.Hom.appLE_comp_appLE (Pi.π X i).left (x i) _ (U i) W (hU i).le
    (finProductAffineBox_le X U i)
  have hEval := (hIn i j).2
  rw [← hcomp, pow_one, pow_one, div_eq_mul_inv, idx.apply_symm_apply] at hEval
  exact hEval.trans (mul_comm _ _)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The nonzero law at the prescribed point is also usable in the generic
compatibility test. The affine chart map specializes the explicit
coordinate products; the factor fraction fields are used only on the
injective side. -/
theorem exists_actualDyadicFrameNonzero_onPoint (D : AbelianProjectiveHeightData J) (m d : ℕ)
    (Q : ℕ → ℕ → Bool → D.index × D.index × D.index → (Fin d → D.index) →
      MvPolynomial ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index)) k)
    (hLaw : DyadicFrameTensorEvaluation D m d Q)
    {n N : ℕ} (X : Fin (n+1) → Over B) (e : ∀ i, X i ⟶ J.toOver)
    (idx : Fin (N+1) ≃ D.index) (c : Fin (n+1) → Fin (N+1))
    (U : ∀ i, (X i).left.Opens)
    (hU : ∀ i, U i = ((e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx)
      ⁻¹ᵁ standardFormChart (k := k) (c i))
    (hW : IsAffineOpen (finProductAffineBox (n+1) X U))
    (q₀ : Over.mk (Spec.algebraMap k L) ⟶ ∏ᶜ X)
    (hq : ⊤ ≤ q₀.left ⁻¹ᵁ finProductAffineBox (n+1) X U)
    (r : Fin (n+1) → ℕ)
    (K : Fin (n+1) → CommAlgCat.{u} k)
    (ρ₀ : ∀ i, Sec (X i).hom (U i) →ₐ[k] K i)
    (ρ : Sec (∏ᶜ X).hom (finProductAffineBox (n+1) X U) →ₐ[k] finFieldTensor k (n+1) K)
    (hρ : Function.Injective ρ)
    (hρ₀ : ∀ i z, ρ (pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
      (finProductAffineBox_le X U i) z) = finFieldTensorInclude k (n+1) K i (ρ₀ i z)) :
    let W := finProductAffineBox (n+1) X U
    let x (i : Fin (n+1)) := (e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx
    let Z (i : Fin (n+1)) (h : D.index) := (x i).appLE _ _ ((hU i).le)
      (homogeneousFormChartRatio (c i) (projectiveCoordinatePower 1 (idx.symm h)))
    let V (i : Fin (n+1)) (h : D.index) : Sec (∏ᶜ X).hom W :=
      pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
        (finProductAffineBox_le X U i) (Z i h)
    let A (i : Fin (n+1)) (h : D.index) := finFieldTensorInclude k (n+1) K i (ρ₀ i (Z i h))
    let inputs {R : Type u} [CommMonoid R] (V' : Fin (n+1) → D.index → R) (i : Fin n) :=
      Sum.elim (fun w : Fin (m+1) → D.index => ∏ l, V' i.succ (w l))
        (fun w : Fin (m+1) → D.index => ∏ l, V' i.castSucc (w l))
    ∃ (χ : Sec (∏ᶜ X).hom W →ₐ[k] L) (z : Fin n → D.index × D.index × D.index),
      affineChartFieldPoint hW χ.toRingHom = q₀.left ∧
        ∀ i, ∃ t : Fin (N+1),
          MvPolynomial.aeval (inputs (fun i j => χ (V i j)) i)
            (Q (r i.succ) (r i.castSucc) true (z i) (fun _ => idx t)) ≠ 0 ∧
          MvPolynomial.aeval (inputs A i)
            (Q (r i.succ) (r i.castSucc) true (z i) (fun _ => idx t)) ≠ 0 := by
  dsimp only
  let W := finProductAffineBox (n+1) X U
  let x (i : Fin (n+1)) := (e i).left ≫ D.embedding ≫ polynomialProjToFinLinear (k := k) idx
  let Z (i : Fin (n+1)) (h : D.index) := (x i).appLE _ _ ((hU i).le)
    (homogeneousFormChartRatio (c i) (projectiveCoordinatePower 1 (idx.symm h)))
  let V (i : Fin (n+1)) (h : D.index) : Sec (∏ᶜ X).hom W :=
    pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
      (finProductAffineBox_le X U i) (Z i h)
  let A (i : Fin (n+1)) (h : D.index) := finFieldTensorInclude k (n+1) K i (ρ₀ i (Z i h))
  obtain ⟨χ,v,hv,hχ,hrep,hNZ,hV⟩ := exists_actualFramePointChart_values D X e idx c U hU hW q₀ hq
  let pt (i : Fin (n+1)) := Additive.ofMul (q₀ ≫ Pi.π X i ≫ e i)
  obtain ⟨b,hb⟩ := exists_dyadicFrameNonzeroSpecialization D m d Q hLaw ρ hρ χ
    v hv hrep pt r V (fun i => (v (pt i) (idx (c i)))⁻¹) (fun i => inv_ne_zero (hNZ i)) hV
  refine ⟨χ,b,hχ,?_⟩
  intro i
  obtain ⟨a,ha,hA⟩ := hb i
  let t := idx.symm a
  refine ⟨t,?_,?_⟩
  · have ht : idx t = a := idx.apply_symm_apply a
    rw [ht]
    have hMap (l : ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index))) :
        χ (Sum.elim (fun w : Fin (m+1) → D.index => ∏ j, V i.succ (w j))
          (fun w : Fin (m+1) → D.index => ∏ j, V i.castSucc (w j)) l) =
        Sum.elim (fun w : Fin (m+1) → D.index => ∏ j, χ (V i.succ (w j)))
          (fun w : Fin (m+1) → D.index => ∏ j, χ (V i.castSucc (w j))) l := by
      cases l <;> simp only [Sum.elim_inl, Sum.elim_inr, map_prod]
    simpa only [hMap] using ha
  · have ht : idx t = a := idx.apply_symm_apply a
    rw [ht]
    have hMap (l : ((Fin (m+1) → D.index) ⊕ (Fin (m+1) → D.index))) :
        ρ (Sum.elim (fun w : Fin (m+1) → D.index => ∏ j, V i.succ (w j))
          (fun w : Fin (m+1) → D.index => ∏ j, V i.castSucc (w j)) l) =
        Sum.elim (fun w : Fin (m+1) → D.index => ∏ j, A i.succ (w j))
          (fun w : Fin (m+1) → D.index => ∏ j, A i.castSucc (w j)) l := by
      cases l <;> simp only [Sum.elim_inl, Sum.elim_inr, map_prod] <;>
        exact Finset.prod_congr rfl fun j _ => hρ₀ _ _
    simpa only [hMap] using hA

end GonalityDensity

#print axioms GonalityDensity.exists_actualFramePointChart_values

#print axioms GonalityDensity.exists_actualDyadicFrameNonzero_onPoint
