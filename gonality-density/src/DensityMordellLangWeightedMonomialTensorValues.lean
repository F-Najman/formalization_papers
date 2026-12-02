import DensityMordellLangProductExternalBoxCoordinates
import DensityMordellLangAuxiliaryCompatibilityChart

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Cube
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped BigOperators

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k] [Infinite k] {J : AbelianVariety k} {n N : ℕ}
local notation "B" => Spec (CommRingCat.of k)
local notation "H" => homogeneousSubmodule k (Fin (N+2) → k)
local notation "P" => Proj H

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Each actual weighted numerator monomial has its specified product of
factor homogeneous fractions as coordinate in one common external basis.
The basis is transported by the very isomorphism defining the monomials. -/
theorem exists_weightedAuxiliaryExternalMonomial_boxValues
    {X : Fin (n + 1) → Over B}
    (j : J.toScheme ⟶ P) (e : ∀ i, X i ⟶ J.toOver)
    (w : Fin (n + 1) → ℕ) (s t : ℕ) (c : Fin (n + 1) → Fin (N + 2)) :
    let Y := (∏ᶜ X).left
    letI : Y.Over B := ⟨(∏ᶜ X).hom⟩
    let f (i : Fin (n + 1)) := (e i).left ≫ j
    let U (i : Fin (n + 1)) := (f i) ⁻¹ᵁ standardFormChart (k := k) (c i)
    let W := finProductAffineBox (n + 1) X U
    let E := weightedAuxiliaryExternalLine e w s t j
    let d := weightedAuxiliaryMultidegree w s t
    ∃ (bE : Γ(E.obj,W)) (hE : W ≤ E.obj.nonvanishingLocus bE),
      ∀ a : ∀ i, Sym (Fin (N+2)) (d i), lineChartValue E bE hE (weightedAuxiliaryExternalMonomial j e w s t a) =
        ∏ i, (Pi.π X i).left.appLE (U i) W (finProductAffineBox_le X U i)
          ((f i).appLE _ _ le_rfl (homogeneousFormChartRatio (c i)
            (((Pi.basisFun k (Fin (N+2))).symmetricAlgebraHomogeneous (d i)) (a i)))) := by
  let Y := (∏ᶜ X).left
  let : Y.Over B := ⟨(∏ᶜ X).hom⟩
  let f (i : Fin (n + 1)) := (e i).left ≫ j
  let U (i : Fin (n + 1)) := (f i) ⁻¹ᵁ standardFormChart (k := k) (c i)
  let W := finProductAffineBox (n + 1) X U
  let E := weightedAuxiliaryExternalLine e w s t j
  let d := weightedAuxiliaryMultidegree w s t
  let L (i : Fin (n + 1)) := (InvertibleSheaf.pullback (f i)).obj (projectiveTwistingLine k (N+1) (d i))
  let R := productExternalLine (n + 1) X L
  let r : E.obj ≅ R.obj := (nonempty_weightedAuxiliaryExternalLine_iso_productExternalLine j e w s t).some
  let b (i : Fin (n + 1)) := pulledBackFormChartGenerator (f i) (c i) (show U i ≤ _ from le_rfl) (d i)
  have hb (i : Fin (n + 1)) : U i ≤ (L i).obj.nonvanishingLocus (b i) := by
    change U i ≤ ((Scheme.Modules.pullback (f i)).obj
      (Proj.twistingSheaf H (d i : ℤ))).nonvanishingLocus ((f i).pullbackSectionsLE _ _ (U i)
        le_rfl (Proj.twistingSheaf.chartGenerator (d i : ℤ)
          (_root_.SymmetricAlgebra.ι k _ (Pi.basisFun k (Fin (N+2)) (c i))) _ _ le_rfl))
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
      Proj.twistingSheaf.nonvanishingLocus_chartGenerator]
    exact le_inf le_rfl le_rfl
  let z := productExternalBoxSection (n + 1) X L U b
  let bE := r.inv.app W z
  have hE : W ≤ E.obj.nonvanishingLocus bE := by
    change W ≤ E.obj.nonvanishingLocus (r.symm.hom.app W z)
    rw [nonvanishingLocus_hom_app r.symm]
    exact productExternalBoxSection_generates (n + 1) X L U b hb
  refine ⟨bE,hE,fun a => ?_⟩
  let P_i (i : Fin (n + 1)) : H (d i) :=
    ((Pi.basisFun k (Fin (N+2))).symmetricAlgebraHomogeneous (d i)) (a i)
  let q (i : Fin (n + 1)) := restrictedHomogeneousFormSection (f i) (P_i i)
  let v (i : Fin (n + 1)) := (f i).appLE _ (U i) le_rfl (homogeneousFormChartRatio (c i) (P_i i))
  have hq (i : Fin (n + 1)) : (L i).obj.presheaf.map (U i).leTop.op (q i) = v i • b i :=
    restrict_homogeneousForm_eq_chartRatio (f i) (c i) le_rfl (P_i i)
  have h := restrict_productExternalSection_eq_boxCoordinates (n + 1) X L U q b v hq
  let p := productExternalSection (n + 1) X L q
  have hn := r.inv.mapPresheaf.naturality_apply W.leTop.op p
  apply injective_smul_of_le_nonvanishingLocus hE
  change _ • bE = _ • bE
  rw [lineChartValue_smul]
  change E.obj.presheaf.map W.leTop.op (r.inv.app ⊤ p) =
    (∏ i, (Pi.π X i).left.appLE (U i) W (finProductAffineBox_le X U i) (v i)) • bE
  change r.inv.app W (R.obj.presheaf.map W.leTop.op p) =
    E.obj.presheaf.map W.leTop.op (r.inv.app ⊤ p) at hn
  rw [← hn]
  change R.obj.presheaf.map W.leTop.op p =
    (∏ i, (Pi.π X i).left.appLE (U i) W (finProductAffineBox_le X U i) (v i)) • z at h
  rw [h, Hom.app_smul]


set_option backward.isDefEq.respectTransparency false in
/-- Tensor values of the genuine weighted numerator monomials are products
of the individual factor values in the indicated field inclusions. -/
theorem exists_weightedAuxiliaryExternalMonomial_tensorValues
    {X : Fin (n + 1) → Over B}
    (j : J.toScheme ⟶ P) (e : ∀ i, X i ⟶ J.toOver)
    (w : Fin (n + 1) → ℕ) (s t : ℕ) (c : Fin (n + 1) → Fin (N + 2))
    (K : Fin (n + 1) → CommAlgCat.{u} k)
    (letU : ∀ i, (X i).left.Opens)
    (hU : ∀ i, letU i = ((e i).left ≫ j) ⁻¹ᵁ standardFormChart (k := k) (c i))
    (hAff : ∀ i, IsAffineOpen (letU i))
    (ρ : ∀ i, Sec (X i).hom (letU i) →ₐ[k] K i) (hρ : ∀ i, Function.Injective (ρ i)) :
    let Y := (∏ᶜ X).left
    letI : Y.Over B := ⟨(∏ᶜ X).hom⟩
    let f (i : Fin (n + 1)) := (e i).left ≫ j
    let W := finProductAffineBox (n + 1) X letU
    let E := weightedAuxiliaryExternalLine e w s t j
    let d := weightedAuxiliaryMultidegree w s t
    ∃ (ρW : Sec (∏ᶜ X).hom W →ₐ[k] finFieldTensor k (n + 1) K),
      Function.Injective ρW ∧
      (∀ i a, ρW (pullA (X i).hom (∏ᶜ X).hom (Pi.π X i).left (Over.w (Pi.π X i))
        (finProductAffineBox_le X letU i) a) = finFieldTensorInclude k (n + 1) K i (ρ i a)) ∧
      ∃ (bE : Γ(E.obj,W)) (hE : W ≤ E.obj.nonvanishingLocus bE),
        ∀ a : ∀ i, Sym (Fin (N+2)) (d i),
          ρW (lineChartValue E bE hE (weightedAuxiliaryExternalMonomial j e w s t a)) =
          ∏ i, finFieldTensorInclude k (n + 1) K i
            (ρ i ((f i).appLE _ _ ((hU i).le) (homogeneousFormChartRatio (c i)
              (((Pi.basisFun k (Fin (N+2))).symmetricAlgebraHomogeneous (d i)) (a i))))) := by
  obtain rfl : letU = fun i => ((e i).left ≫ j) ⁻¹ᵁ standardFormChart (k := k) (c i) := funext hU
  let U (i : Fin (n + 1)) := ((e i).left ≫ j) ⁻¹ᵁ standardFormChart (k := k) (c i)
  let W := finProductAffineBox (n + 1) X U
  let : (∏ᶜ X).left.Over B := ⟨(∏ᶜ X).hom⟩
  obtain ⟨_, ρW, heρ, hPres⟩ :=
    exists_injective_finProductAffineBox_to_tensor_factorwise (n + 1) X U hAff K ρ hρ
  obtain ⟨bE,hE,hVal⟩ := exists_weightedAuxiliaryExternalMonomial_boxValues j e w s t c
  refine ⟨ρW,heρ,hPres,bE,hE,fun a => ?_⟩
  rw [hVal, map_prod]
  exact Finset.prod_congr rfl fun i _ => hPres i _

end
end GonalityDensity

#print axioms GonalityDensity.exists_weightedAuxiliaryExternalMonomial_boxValues
#print axioms GonalityDensity.exists_weightedAuxiliaryExternalMonomial_tensorValues
