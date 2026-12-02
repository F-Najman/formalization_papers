import DensityMordellLangFiniteExternalSectionSpan
import DensityMordellLangAuxiliaryFrameHomogeneousLift

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped BigOperators

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k]
local notation "B" => Spec (CommRingCat.of k)
local notation "P[" N "]" => Proj (homogeneousSubmodule k (Fin ((N : ℕ) + 2) → k))

set_option backward.isDefEq.respectTransparency false in
/-- Actual multihomogeneous monomials in the chosen embeddings span the
external section space once each factor degree passes its restriction bound. -/
theorem exists_span_productHomogeneousMonomials (n : ℕ) (X : Fin n → Over B)
    (hG : ∀ i, GeometricallyIntegral (X i).hom)
    (N : Fin n → ℕ) (e : ∀ i, (X i).left ⟶ P[N i]) [∀ i, IsClosedImmersion (e i)]
    (he : ∀ i, e i ≫ projToSpec k (Fin (N i + 2) → k) = (X i).hom) :
    ∃ z : Fin n → ℕ, ∀ (d : Fin n → ℕ), (∀ i, z i ≤ d i) →
      letI : (∏ᶜ X).left.Over B := ⟨(∏ᶜ X).hom⟩
      let L (i : Fin n) := (InvertibleSheaf.pullback (e i)).obj (projectiveTwistingLine k (N i + 1) (d i))
      Submodule.span k (Set.range (fun a : ∀ i, Sym (Fin (N i + 2)) (d i) =>
        productExternalSection n X L (fun i =>
          restrictedHomogeneousFormSection (e i)
            (((Pi.basisFun k (Fin (N i + 2))).symmetricAlgebraHomogeneous (d i)) (a i))))) = ⊤ := by
  letI (i : Fin n) : (X i).left.Over B := ⟨(X i).hom⟩
  haveI (i : Fin n) : (e i).IsOver B := by
    constructor
    rw [over_eq_projToSpec]
    exact he i
  have hP (i : Fin n) : (X i).left.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k (e i)
  choose z hz using fun i => exists_span_restrictedHomogeneousMonomials (e i)
  refine ⟨z, fun d hd => ?_⟩
  exact span_productExternalSection n X hP hG _ _ (fun i => hz i (d i) (hd i))


set_option backward.isDefEq.respectTransparency false in
/-- The actual weighted numerator line is the iterated external line used
to build multihomogeneous monomial sections. -/
theorem nonempty_weightedAuxiliaryExternalLine_iso_productExternalLine
    [Infinite k] {J : AbelianVariety k} {n N : ℕ} {X : Fin (n + 1) → Over B}
    (j : J.toScheme ⟶ Proj (homogeneousSubmodule k (Fin (N + 1) → k)))
    (e : ∀ i, X i ⟶ J.toOver) (w : Fin (n + 1) → ℕ) (s t : ℕ) :
    let d := weightedAuxiliaryMultidegree w s t
    let L (i : Fin (n + 1)) := (InvertibleSheaf.pullback ((e i).left ≫ j)).obj
      (projectiveTwistingLine k N (d i))
    Nonempty ((weightedAuxiliaryExternalLine e w s t j).obj ≅ (productExternalLine (n + 1) X L).obj) := by
  dsimp only
  apply LineBundleClass.mk_eq_mk_iff.mp
  rw [mk_weightedAuxiliaryExternalLine, mk_productExternalLine]
  apply Finset.prod_congr rfl
  intro i _
  rw [← LineBundleClass.pullback_mk, mk_projectiveTwistingLine k N
    (weightedAuxiliaryMultidegree w s t i : ℤ),
    LineBundleClass.pullback_zpow, zpow_natCast, ← LineBundleClass.pullback_comp]


section WeightedNumerators


set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite family of actual multihomogeneous monomial sections of the
weighted external numerator line. -/
def weightedAuxiliaryExternalMonomial
    [Infinite k] {J : AbelianVariety k} {n N : ℕ} {X : Fin (n + 1) → Over B}
    (j : J.toScheme ⟶ Proj (homogeneousSubmodule k (Fin (N + 2) → k)))
    (e : ∀ i, X i ⟶ J.toOver) (w : Fin (n + 1) → ℕ) (s t : ℕ)
    (a : ∀ i : Fin (n + 1), Sym (Fin (N + 2)) (weightedAuxiliaryMultidegree w s t i)) :
    ↑((weightedAuxiliaryExternalLine e w s t j).obj.presheaf.obj
      (Opposite.op (⊤ : (∏ᶜ X).left.Opens))) := by
  let d := weightedAuxiliaryMultidegree w s t
  let L (i : Fin (n + 1)) := (InvertibleSheaf.pullback ((e i).left ≫ j)).obj
    (projectiveTwistingLine k (N + 1) (d i))
  let r : (weightedAuxiliaryExternalLine e w s t j).obj ≅ (productExternalLine (n + 1) X L).obj :=
    (nonempty_weightedAuxiliaryExternalLine_iso_productExternalLine j e w s t).some
  exact r.inv.app ⊤ (productExternalSection (n + 1) X L (fun i =>
    restrictedHomogeneousFormSection ((e i).left ≫ j)
      (((Pi.basisFun k (Fin (N + 2))).symmetricAlgebraHomogeneous (d i)) (a i))))

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- The actual weighted numerator line admits the fixed ambient
multihomogeneous monomials as a spanning family after factorwise Serre thresholds. -/
theorem exists_span_weightedAuxiliaryExternalMonomial
    [Infinite k] {J : AbelianVariety k} {n N : ℕ} {X : Fin (n + 1) → Over B}
    (j : J.toScheme ⟶ Proj (homogeneousSubmodule k (Fin (N + 2) → k)))
    (e : ∀ i, X i ⟶ J.toOver) (w : Fin (n + 1) → ℕ) [IsClosedImmersion j] [j.IsOver B]
    [∀ i, IsClosedImmersion (e i).left] (hG : ∀ i, GeometricallyIntegral (X i).hom) :
    ∃ z : Fin (n + 1) → ℕ, ∀ s t : ℕ,
      (∀ i, z i ≤ weightedAuxiliaryMultidegree w s t i) →
      letI : (∏ᶜ X).left.Over B := ⟨(∏ᶜ X).hom⟩
      Submodule.span k (Set.range (weightedAuxiliaryExternalMonomial j e w s t)) = ⊤ := by
  letI (i : Fin (n + 1)) : (X i).left.Over B := ⟨(X i).hom⟩
  let f (i : Fin (n + 1)) := (e i).left ≫ j
  haveI (i : Fin (n + 1)) : (e i).left.IsOver B := ⟨Over.w (e i)⟩
  haveI (i : Fin (n + 1)) : (f i).IsOver B := inferInstanceAs (((e i).left ≫ j).IsOver B)
  haveI (i : Fin (n + 1)) : IsClosedImmersion (f i) := inferInstanceAs (IsClosedImmersion ((e i).left ≫ j))
  obtain ⟨z, hz⟩ := exists_span_productHomogeneousMonomials (n + 1) X hG (fun _ => N) f
    (fun i => by have h := (inferInstance : (f i).IsOver B).comp_over
                 rw [over_eq_projToSpec] at h
                 exact h)
  refine ⟨z, fun s t hD => ?_⟩
  let W := (∏ᶜ X)
  let : W.left.Over B := ⟨W.hom⟩
  let d := weightedAuxiliaryMultidegree w s t
  let L (i : Fin (n + 1)) := (InvertibleSheaf.pullback (f i)).obj (projectiveTwistingLine k (N + 1) (d i))
  let E := weightedAuxiliaryExternalLine e w s t j
  let R := productExternalLine (n + 1) X L
  let r : E.obj ≅ R.obj := (nonempty_weightedAuxiliaryExternalLine_iso_productExternalLine j e w s t).some
  let fR : Γ(R.obj, ⊤) →ₗ[k] Γ(E.obj, ⊤) :=
    { toFun := r.inv.app ⊤
      map_add' x y := by change r.inv.app ⊤ (x + y) = _; rw [map_add]
      map_smul' c q := by
        change r.inv.app ⊤ (c • q) = c • r.inv.app ⊤ q
        rw [base_smul_globalSections, base_smul_globalSections, Scheme.Modules.Hom.app_smul] }
  have hSurj : Function.Surjective fR :=
    (ConcreteCategory.bijective_of_isIso (r.inv.app ⊤)).surjective
  have hmap := congrArg (Submodule.map fR) (hz d hD)
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr hSurj] at hmap
  rw [← Set.range_comp] at hmap
  exact hmap

end WeightedNumerators

end
end GonalityDensity

#print axioms GonalityDensity.exists_span_productHomogeneousMonomials
#print axioms GonalityDensity.nonempty_weightedAuxiliaryExternalLine_iso_productExternalLine
#print axioms GonalityDensity.exists_span_weightedAuxiliaryExternalMonomial
