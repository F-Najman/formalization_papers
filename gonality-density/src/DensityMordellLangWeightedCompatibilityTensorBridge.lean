import DensityMordellLangActualPlusFrameCompatibilityTest

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Cube
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped BigOperators MonObj

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k] [Infinite k] {J : AbelianVariety k} {n N : ℕ}
local notation "B" => Spec (CommRingCat.of k)
local notation "H" => homogeneousSubmodule k (Fin (N+2) → k)
local notation "P" => Proj H

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The actual weighted compatibility kernel is given by the cross-products
of the explicit factorwise monomial values and the actual adjacent-sum
frame values after clearing one common denominator. The test works for
every coefficient tuple in the fixed ambient multidegree. -/
theorem exists_weightedAuxiliaryCompatibility_tensorTest
    {X : Fin (n + 1) → Over B} [IsIntegral (∏ᶜ X).left]
    (j : J.toScheme ⟶ P) (e : ∀ i, X i ⟶ J.toOver)
    (w : Fin (n + 1) → ℕ) (s t : ℕ) (c : Fin (n + 1) → Fin (N + 2))
    (K : Fin (n + 1) → CommAlgCat.{u} k)
    (U : ∀ i, (X i).left.Opens)
    (hU : ∀ i, U i = ((e i).left ≫ j) ⁻¹ᵁ standardFormChart (k := k) (c i))
    (hAff : ∀ i, IsAffineOpen (U i))
    (hgen : genericPoint (∏ᶜ X).left ∈ finProductAffineBox (n + 1) X U)
    (ρ : ∀ i, Sec (X i).hom (U i) →ₐ[k] K i) (hρ : ∀ i, Function.Injective (ρ i))
    (F : InvertibleSheaf (∏ᶜ X).left)
    (isoFM : F.obj ⊗
      (finTensorLine n (fun i => (InvertibleSheaf.pullback
        ((weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫ j)).obj
          (projectiveTwistingLine k (N + 1) s))).obj ≅ (weightedAuxiliaryExternalLine e w s t j).obj) :
    let Y := (∏ᶜ X).left
    letI : Y.Over B := ⟨(∏ᶜ X).hom⟩
    let W := finProductAffineBox (n + 1) X U
    let f (i : Fin (n + 1)) := (e i).left ≫ j
    let g (i : Fin n) := (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫ j
    let D (i : Fin n) := (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k (N + 1) s)
    let M := finTensorLine n D
    let p (a : Fin n → Fin (N + 2)) := finTensorSection n D ⊤ (fun i =>
      restrictedHomogeneousFormSection (g i) (projectiveCoordinatePower s (a i)))
    let E := weightedAuxiliaryExternalLine e w s t j
    let d := weightedAuxiliaryMultidegree w s t
    let Ind := ∀ i : Fin (n + 1), Sym (Fin (N+2)) (d i)
    let A (a : Ind) :=
      ∏ i, finFieldTensorInclude k (n + 1) K i
        (ρ i ((f i).appLE _ _ ((hU i).le) (homogeneousFormChartRatio (c i)
          (((Pi.basisFun k (Fin (N+2))).symmetricAlgebraHomogeneous (d i)) (a i)))))
    ∃ (ρW : Sec (∏ᶜ X).hom W →ₐ[k] finFieldTensor k (n + 1) K),
      Function.Injective ρW ∧
      (∀ i a, ρW (pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
        (finProductAffineBox_le X U i) a) = finFieldTensorInclude k (n + 1) K i (ρ i a)) ∧
        ∃ (b : Γ(Y,W)) (v : Fin n → Fin (N + 2)), let V := Y.basicOpen b
          ∃ (_ : genericPoint Y ∈ V)
            (hv : ∀ i, V ≤ (g i) ⁻¹ᵁ standardFormChart (k := k) (v i))
            (m : ℕ) (C : (Fin n → Fin (N + 2)) → Γ(Y,W)),
          let res := (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
          (∀ a, res (C a) =
            (∏ i, (g i).appLE _ V (hv i) (homogeneousFormChartRatio (v i)
              (projectiveCoordinatePower s (a i)))) * (res b)^m) ∧
          ∀ x : (Fin n → Fin (N + 2)) → Ind → k,
            let num (a : Fin n → Fin (N + 2)) := ∑ b, algebraMap k (finFieldTensor k (n + 1) K) (x a b) * A b
            externalAuxiliaryCompatibility (k := k) F M E isoFM p
              (fun a => ∑ b, x a b • weightedAuxiliaryExternalMonomial j e w s t b) = 0 ↔
                ∀ a b, num a * ρW (C b) = num b * ρW (C a) := by
  let Y := (∏ᶜ X).left
  let : Y.Over B := ⟨(∏ᶜ X).hom⟩
  let W := finProductAffineBox (n + 1) X U
  let g (i : Fin n) := (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => J.toOver) i).left ≫ j
  let E := weightedAuxiliaryExternalLine e w s t j
  have hW : IsAffineOpen W := (exists_injective_finProductAffineBox_to_tensor (n + 1)
    X U hAff K ρ hρ).1
  obtain ⟨ρW,hρW,hPres,bE,hE,hVal⟩ := exists_weightedAuxiliaryExternalMonomial_tensorValues
    j e w s t c K U hU hAff ρ hρ
  obtain ⟨b,v,hb,hv,m,C,hC,hTest⟩ := exists_actualPlusFrameCompatibility_cleared g s F E isoFM
    hW hgen bE hE ρW.toRingHom hρW
  refine ⟨ρW,hρW,hPres,b,v,hb,hv,m,C,hC,fun x => ?_⟩
  have ht := hTest (fun a => ∑ b, x a b • weightedAuxiliaryExternalMonomial j e w s t b)

  have hScalar (r : k) : ρW (((Y.baseRingToStructurePresheaf k).app (op W)) r) =
      algebraMap k (finFieldTensor k (n + 1) K) r := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    exact ρW.commutes r
  have hNum (a : Fin n → Fin (N + 2)) :
      ρW.toRingHom (lineChartValue E bE hE (∑ b, x a b •
        weightedAuxiliaryExternalMonomial j e w s t b)) =
      ∑ b, algebraMap k (finFieldTensor k (n + 1) K) (x a b) *
        (∏ i, finFieldTensorInclude k (n + 1) K i
          (ρ i (((e i).left ≫ j).appLE _ _ ((hU i).le) (homogeneousFormChartRatio (c i)
            (((Pi.basisFun k (Fin (N+2))).symmetricAlgebraHomogeneous
              (weightedAuxiliaryMultidegree w s t i)) (b i)))))) := by
    rw [lineChartValue_baseSum, map_sum]
    apply Finset.sum_congr rfl
    intro b hb'
    rw [map_mul]
    exact congrArg₂ (· * ·) (hScalar (x a b)) (hVal b)
  have hCross (i j : Fin n → Fin (N + 2)) := congrArg₂ Eq
    (congrArg (· * ρW (C j)) (hNum i)) (congrArg (· * ρW (C i)) (hNum j))
  exact ht.trans ⟨fun h i j => Eq.mp (hCross i j) (h i j),
    fun h i j => Eq.mpr (hCross i j) (h i j)⟩

end
end GonalityDensity

#print axioms GonalityDensity.exists_weightedAuxiliaryCompatibility_tensorTest
