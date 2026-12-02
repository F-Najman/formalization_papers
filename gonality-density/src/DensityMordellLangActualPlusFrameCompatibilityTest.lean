import DensityMordellLangAuxiliaryCompatibilityClearing
import DensityMordellLangWeightedMonomialTensorValues

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped BigOperators

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k] [Infinite k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
variable [IsIntegral Y] {n N : ℕ}
local notation "H" => homogeneousSubmodule k (Fin (N+1) → k)
local notation "P" => Proj H

set_option backward.isDefEq.respectTransparency false in
private theorem exists_principalOpen_on_commonProjectiveChart
    (g : Fin n → (Y ⟶ P)) {W : Y.Opens} (hW : IsAffineOpen W) (hgen : genericPoint Y ∈ W) :
    ∃ (d : Γ(Y,W)) (c : Fin n → Fin (N+1)), genericPoint Y ∈ Y.basicOpen d ∧
      ∀ i, Y.basicOpen d ≤ (g i) ⁻¹ᵁ standardFormChart (k := k) (c i) := by
  classical
  let V := Fin (N+1) → k
  let b := Pi.basisFun k (Fin (N+1))
  have hCover : (⨆ c : Fin (N+1), standardFormChart (k := k) c) = ⊤ :=
    iSup_basicOpen_ι_eq_top k V b (Module.Basis.span_eq b)
  have hc (i : Fin n) : ∃ c : Fin (N+1), g i (genericPoint Y) ∈ standardFormChart (k := k) c := by
    exact TopologicalSpace.Opens.mem_iSup.mp
      (hCover.symm ▸ TopologicalSpace.Opens.mem_top (g i (genericPoint Y)))
  choose c hc using hc
  let U (i : Fin n) := (g i) ⁻¹ᵁ standardFormChart (k := k) (c i)
  have hU (s : Finset (Fin n)) : genericPoint Y ∈ s.inf U := by
    induction s using Finset.induction_on with
    | empty => exact TopologicalSpace.Opens.mem_top _
    | insert i s hi ih => rw [Finset.inf_insert]; exact ⟨hc i, ih⟩
  have hh : ({genericPoint Y} : Set Y) ⊆ (Finset.univ.inf U : Y.Opens) :=
    Set.singleton_subset_iff.mpr (hU Finset.univ)
  obtain ⟨d,hd,hSub⟩ := hW.exists_basicOpen_superset_le
    (W := Finset.univ.inf U) (Set.finite_singleton _)
    (Set.singleton_subset_iff.mpr hgen) hh
  exact ⟨d,c,hd (Set.mem_singleton _), fun i => hSub.trans (Finset.inf_le (Finset.mem_univ i))⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- On an affine numerator box, choose a single principal plus chart.
Actual plus frame coefficients are the prescribed products of projective
fractions there. Clearing their sole common denominator gives the exact
compatibility test in the original faithful field-tensor target. -/
theorem exists_actualPlusFrameCompatibility_cleared
    (g : Fin n → (Y ⟶ P)) (s : ℕ)
    (F E : InvertibleSheaf Y)
    (e : F.obj ⊗ (finTensorLine n (fun i =>
      (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k N s))).obj ≅ E.obj)
    {W : Y.Opens} (hW : IsAffineOpen W) (hgen : genericPoint Y ∈ W)
    (bE : Γ(E.obj,W)) (hE : W ≤ E.obj.nonvanishingLocus bE)
    {R : Type*} [CommRing R] (ρ : Γ(Y,W) →+* R) (hρ : Function.Injective ρ) :
    let D (i : Fin n) := (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k N s)
    let M := finTensorLine n D
    let p (a : Fin n → Fin (N+1)) := finTensorSection n D ⊤ (fun i =>
      restrictedHomogeneousFormSection (g i) (projectiveCoordinatePower s (a i)))
    ∃ (d : Γ(Y,W)) (c : Fin n → Fin (N+1)), let U := Y.basicOpen d
      ∃ (_ : genericPoint Y ∈ U)
        (hc : ∀ i, U ≤ (g i) ⁻¹ᵁ standardFormChart (k := k) (c i))
        (m : ℕ) (C : (Fin n → Fin (N+1)) → Γ(Y,W)),
        let f := (Y.presheaf.map (homOfLE (Y.basicOpen_le d)).op).hom
        (∀ a, f (C a) =
          (∏ i, (g i).appLE _ U (hc i) (homogeneousFormChartRatio (c i)
            (projectiveCoordinatePower s (a i)))) * (f d)^m) ∧
        ∀ q : (Fin n → Fin (N+1)) → Γ(E.obj, ⊤),
          externalAuxiliaryCompatibility (k := k) F M E e p q = 0 ↔
            ∀ i j, ρ (lineChartValue E bE hE (q i)) * ρ (C j) =
              ρ (lineChartValue E bE hE (q j)) * ρ (C i) := by
  let D (i : Fin n) := (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k N s)
  let M := finTensorLine n D
  let p (a : Fin n → Fin (N+1)) := finTensorSection n D ⊤ (fun i =>
    restrictedHomogeneousFormSection (g i) (projectiveCoordinatePower s (a i)))
  obtain ⟨d,c,hU,hc⟩ := exists_principalOpen_on_commonProjectiveChart g hW hgen
  let U := Y.basicOpen d
  let i : U ⟶ W := homOfLE (Y.basicOpen_le d)
  let : Nonempty U := ⟨⟨genericPoint Y,hU⟩⟩
  let bE' := E.obj.presheaf.map i.op bE
  have hE' : U ≤ E.obj.nonvanishingLocus bE' := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl (i.le.trans hE)
  let bM := finTensorSection n D U (fun i => pulledBackFormChartGenerator (g i) (c i) (hc i) s)
  have hM : U ≤ M.obj.nonvanishingLocus bM := tensorHomogeneousChartGenerator_generates n g (fun _ => s) c hc
  let v (a : Fin n → Fin (N+1)) : Γ(Y,U) :=
    ∏ j, (g j).appLE _ U (hc j) (homogeneousFormChartRatio (c j) (projectiveCoordinatePower s (a j)))
  have hM' (a : Fin n → Fin (N+1)) : lineChartValue M bM hM (p a) = v a :=
    lineChartValue_finTensorHomogeneousForms n g (fun _ => s)
      (fun j => projectiveCoordinatePower s (a j)) c hc
  let f := (Y.presheaf.map i.op).hom
  have := hW.isLocalization_basicOpen d
  obtain ⟨m,C,hClear⟩ := exists_clear_finite_away_denominators d v
  have hd : IsUnit (f d) := IsLocalization.map_units Γ(Y,U) (⟨d, ⟨1,pow_one _⟩⟩ : Submonoid.powers d)
  have hInj : Function.Injective f := AlgebraicGeometry.map_injective_of_isIntegral Y i
  refine ⟨d,c,hU,hc,m,C,hClear,fun q => ?_⟩
  let a (j : Fin n → Fin (N+1)) := lineChartValue E bE hE (q j)
  have hE'' (j : Fin n → Fin (N+1)) : lineChartValue E bE' hE' (q j) = f (a j) := by
    apply injective_smul_of_le_nonvanishingLocus hE'
    change _ • bE' = _ • bE'
    rw [lineChartValue_smul]
    have hh := congrArg (E.obj.presheaf.map i.op) (lineChartValue_smul E bE hE (q j))
    rw [Scheme.Modules.map_smul] at hh
    exact (show E.obj.presheaf.map U.leTop.op (q j) =
      E.obj.presheaf.map i.op (E.obj.presheaf.map W.leTop.op (q j)) by
      rw [← Functor.map_comp_apply, ← op_comp]; rfl).trans hh.symm
  have hLoc := externalAuxiliaryCompatibility_eq_zero_iff_tensorValues (k := k) F M E e p q hU
    (RingHom.id _) Function.injective_id bE' bM hE' hM
  simp only [RingHom.id_apply, hE'', hM'] at hLoc
  refine hLoc.trans ?_
  change (∀ i j, f (a i) * v j = f (a j) * v i) ↔
    (∀ i j, ρ (a i) * ρ (C j) = ρ (a j) * ρ (C i))
  have he (i j : Fin n → Fin (N+1)) : f (a i * C j) = (f (a i) * v j) * (f d)^m := by
    rw [map_mul, show f (C j) = v j * (f d)^m from hClear j, mul_assoc]
  constructor
  · intro h i j
    rw [← map_mul, ← map_mul]
    exact congrArg ρ (hInj (by rw [he, he, h i j]))
  · intro h i j
    have hh := h i j
    rw [← map_mul, ← map_mul] at hh
    have h' := congrArg f (hρ hh)
    rw [he, he] at h'
    exact (hd.pow m).mul_left_inj.mp h'

end
end GonalityDensity

#print axioms GonalityDensity.exists_actualPlusFrameCompatibility_cleared
