import DensityMordellLangQuotientRound4QuotientSheafTests
import DensityPicardChartGluing

/-!
# Gluing represented open charts of a relation quotient
-/

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {B : Scheme.{u}} {R X : Over B} (p₁ p₂ : R ⟶ X)

local notation "𝒫" => relationQuotientPresheaf p₁ p₂
local notation "classOf" => relationQuotientClass p₁ p₂

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A family of represented open charts whose lifts cover the original
scheme represents its fppf quotient. The covering criterion is tested by
actual source points, even for quotient sections without global representatives. -/
theorem isRepresentable_relationQuotient_of_covering_charts
    {ι : Type u} {Q U : ι → Over B} (j : ∀ i, U i ⟶ X) (c : ∀ i, (𝒫).obj (op (Q i)))
    (hMono : ∀ i (T : Over B), Function.Injective (fun b : T ⟶ Q i ↦ (𝒫).map b.op (c i)))
    (hActual : ∀ i {T : Over B} (a : T ⟶ X),
      (∃ b : T ⟶ Q i, (𝒫).map b.op (c i) = classOf a) ↔ Set.range a.left ⊆ Set.range (j i).left)
    (hOpen : ∀ i (T : Over B) (z : (𝒫).obj (op T)), ∃ W : T.left.Opens,
      ∀ {V : Over B} (f : V ⟶ T), (∃ b : V ⟶ Q i, (𝒫).map b.op (c i) = (𝒫).map f.op z) ↔
        Set.range f.left ⊆ (W : Set T.left))
    (hJ : ∀ i, IsOpenImmersion (j i).left)
    (hCover : ∀ x : X.left, ∃ i, x ∈ Set.range (j i).left) : (𝒫).IsRepresentable := by
  have hFppf : Presieve.IsSheaf (Scheme.fppfTopology.over B) 𝒫 :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (schemeRelationQuotientSheaf p₁ p₂).property
  have hZar : Presieve.IsSheaf (Scheme.zariskiTopology.over B) 𝒫 :=
    Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono Scheme.zariskiTopology_le_fppfTopology B) hFppf
  refine isRepresentable_over_of_open_scheme_charts c hZar hMono hOpen ?_
  intro T z x
  obtain ⟨σ, V, f, a, _, _, hC, hA⟩ := exists_fppf_representatives_of_relationQuotient p₁ p₂ z
  obtain ⟨s, y, hy⟩ := hC x
  obtain ⟨i, hi⟩ := hCover ((a s).left y)
  obtain ⟨W, hW⟩ := hOpen i T z
  have := hJ i
  let V₁ := (a s).left ⁻¹ᵁ (j i).left.opensRange
  let k : Over.mk (V₁.ι ≫ (V s).hom) ⟶ V s := Over.homMk V₁.ι rfl
  have hmem : y ∈ V₁ := hi
  have hRange : Set.range (k ≫ a s).left ⊆ Set.range (j i).left := by
    rintro _ ⟨w, rfl⟩
    exact w.property
  obtain ⟨b, hb⟩ := (hActual i (k ≫ a s)).mpr hRange
  have hRect : (𝒫).map b.op (c i) = (𝒫).map (k ≫ f s).op z := by
    rw [hb, op_comp, Functor.map_comp_apply, ← hA, relationQuotientClass_map]
  have hImg := (hW (k ≫ f s)).mp ⟨b, hRect⟩
  have hx : x ∈ W := hImg ⟨⟨y, hmem⟩, hy⟩
  let w : Over.mk (W.ι ≫ T.hom) ⟶ T := Over.homMk W.ι rfl
  obtain ⟨h, hh⟩ := (hW w).mpr (by change Set.range W.ι ⊆ (W : Set T.left); rw [W.range_ι])
  exact ⟨W, i, h, hx, hh.symm⟩

#print axioms isRepresentable_relationQuotient_of_covering_charts

end
end GonalityDensity
