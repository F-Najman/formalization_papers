import DensityPolarizedFlagMeets
import DensityHorizontalFibreComplement
import DensitySlicedMixedInequality

/-!
# The common polarized flag meets each vertical fibre divisor

The fibre of the horizontal divisor is an effective Cartier divisor of
the parameter. It is nonempty by dominance of the first projection.
An ample flag of the required length meets this fibre, giving a point
in the actual intersection on the sliced product.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme Scheme.IdealSheafData

variable {K : Type u} [Field K] {A B C : Scheme.{u}}
  [A.Over (Spec (.of K))] [A.IsProjectiveOver K] [IsIntegral A]
  (c : C ⟶ Spec (.of K)) [IsSeparated c] [Nontrivial C]
  (b : B ⟶ Spec (.of K)) (i : B ⟶ A) (hi : i ≫ (A ↘ Spec (.of K)) = b)

local notation "a" => (A ↘ Spec (CommRingCat.of K))
local notation "X" => (pullback c a : Scheme)
local notation "Y" => (pullback c b : Scheme)

set_option backward.isDefEq.respectTransparency false in
/-- A finite horizontal divisor of a product that dominates the curve meets
each rational fibre on the actual product with the common ample curve flag. -/
theorem nonempty_vertical_overlap_on_ampleFlag
    {H : LineBundleClass A} (hH : H.IsAmple) {n : ℕ}
    (flag : PolarizedCartierFlag H B i n)
    (hDim : (((n + 1 : ℕ)) : WithBot ℕ∞) ≤ topologicalKrullDim A)
    {I : (X).IdealSheafData} (hI : I.IsEffectiveCartier)
    [IsFinite (I.subschemeι ≫ pullback.snd c a)]
    (hHorizontal : ∀ z ∈ genericPoints I.subscheme,
      Dense ((I.subschemeι ≫ pullback.fst c a) '' closure {z}))
    (hSurj : Function.Surjective (I.subschemeι ≫ pullback.fst c a))
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _) :
    let j : Y ⟶ X := pullback.map c b c a (𝟙 _) i (𝟙 _) (by simp) (by simp [hi])
    let J := (productFiber c b x hx).ker
    Nonempty (J.comap (I.comap j).subschemeι).subscheme := by
  dsimp only
  let j : Y ⟶ X := pullback.map c b c a (𝟙 _) i (𝟙 _) (by simp) (by simp [hi])
  let fa := productFiber c a x hx
  let fb := productFiber c b x hx
  let D := I.comap fa
  have ha := exists_productFiber_point_notMem_support_of_horizontal c a I hHorizontal x hx
  have hDC : D.IsEffectiveCartier := by
    obtain ⟨y, hy⟩ := ha
    exact hI.comap_of_isIntegral fa
      ((genericPoint_specializes y).mem_open (I.support.isClosed.isOpen_compl.preimage fa.continuous) hy)
  have hData : Nonempty D.subscheme := by
    obtain ⟨y, hy⟩ := hSurj (x (IsLocalRing.closedPoint K))
    have hr : Set.range fa = (pullback.fst c a) ⁻¹' Set.range x :=
      Scheme.Pullback.range_fst_of_isPullback (isPullback_productFiber c a x hx)
    have hy' : I.subschemeι y ∈ Set.range fa := by
      rw [hr]
      exact ⟨IsLocalRing.closedPoint K, hy.symm⟩
    obtain ⟨z, hz⟩ := hy'
    have hs : z ∈ (D.support : Set A) := by
      rw [show D = I.comap fa from rfl, support_comap]
      change fa z ∈ (I.support : Set X)
      rw [hz, ← I.range_subschemeι]
      exact Set.mem_range_self y
    rw [← D.range_subschemeι] at hs
    obtain ⟨w, _⟩ := hs
    exact ⟨w⟩
  have hD : (n : WithBot ℕ∞) ≤ topologicalKrullDim D.subscheme := by
    apply (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp
    simpa only [Nat.cast_add, Nat.cast_one] using
      hDim.trans (topologicalKrullDim_le_cartier_add_one (K := K) hDC)
  obtain ⟨z⟩ := flag.nonempty_comap_of_dim_ge (K := K) hH D hD
  let w := (D.comap i).subschemeι z
  have hs : w ∈ ((D.comap i).support : Set B) := by
    rw [← (D.comap i).range_subschemeι]
    exact Set.mem_range_self _
  have hComm : fb ≫ j = i ≫ fa := by
    apply pullback.hom_ext <;> simp [fb, j, productFiber, fa, Category.assoc]
    simpa only [Category.assoc] using congrArg (fun v ↦ v ≫ x) hi.symm
  rw [show D = I.comap fa from rfl, ← comap_comp, ← hComm, comap_comp, support_comap] at hs
  change fb w ∈ ((I.comap j).support : Set Y) at hs
  rw [← (I.comap j).range_subschemeι] at hs
  obtain ⟨v, hv⟩ := hs
  have hf : IsClosedImmersion fb := productFiber_isClosedImmersion c b x hx
  have hfV : fb w ∈ (fb.ker.support : Set Y) := by
    rw [Scheme.Hom.support_ker]
    exact subset_closure (Set.mem_range_self w)
  have hOver : v ∈ ((fb.ker.comap (I.comap j).subschemeι).support :
      Set (I.comap j).subscheme) := by
    rw [support_comap]
    change (I.comap j).subschemeι v ∈ (fb.ker.support : Set Y)
    rwa [hv]
  rw [← (fb.ker.comap (I.comap j).subschemeι).range_subschemeι] at hOver
  obtain ⟨u, _⟩ := hOver
  exact ⟨u⟩

set_option backward.isDefEq.respectTransparency false in
/-- If the chosen fibre meets the sliced divisor properly, its actual
intersection with the divisor on the ample slice is strictly positive. -/
theorem positive_vertical_intersection_on_ampleFlag
    [C.Over (Spec (.of K))] [C.IsProjectiveOver K] (hc : c = C ↘ Spec (.of K))
    [SmoothOfRelativeDimension 1 c]
    {H : LineBundleClass A} (hH : H.IsAmple) {n : ℕ}
    (flag : PolarizedCartierFlag H B i n)
    (hDim : (((n + 1 : ℕ)) : WithBot ℕ∞) ≤ topologicalKrullDim A)
    {I : (X).IdealSheafData} (hI : I.IsEffectiveCartier)
    [IsFinite (I.subschemeι ≫ pullback.snd c a)]
    (hHorizontal : ∀ z ∈ genericPoints I.subscheme,
      Dense ((I.subschemeι ≫ pullback.fst c a) '' closure {z}))
    (hSurj : Function.Surjective (I.subschemeι ≫ pullback.fst c a))
    (x : Spec (.of K) ⟶ C) (hx : x ≫ c = 𝟙 _)
    {D : (Y).IdealSheafData} (hD : D.IsEffectiveCartier)
    (hD_eq : D = I.comap (pullback.map c b c a (𝟙 _) i (𝟙 _) (by simp) (by simp [hi])))
    (hDdim : topologicalKrullDim D.subscheme ≤ 1)
    (hProper : ((productFiber c b x hx).ker.comap D.subschemeι).IsEffectiveCartier) :
    letI : (Y).Over (Spec (.of K)) := ⟨pullback.fst c b ≫ c⟩
    0 < Chow.classIntersectionNumber K Y (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk
        (isEffectiveCartier_ker_productFiber c b x hx).toInvertibleSheaf)⁻¹ := by
  subst c
  let : B.Over (Spec (.of K)) := ⟨b⟩
  have : i.IsOver (Spec (.of K)) := ⟨hi⟩
  have : IsClosedImmersion i := flag.isClosedImmersion
  have : B.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K i
  let : (pullback (C ↘ Spec (.of K)) b : Scheme).Over (Spec (.of K)) :=
    ⟨pullback.fst (C ↘ Spec (.of K)) b ≫ (C ↘ Spec (.of K))⟩
  have : (pullback (C ↘ Spec (.of K)) b : Scheme).IsProjectiveOver K :=
    isProjectiveOver_product (R := K) («X» := C) («Y» := B)
  have hNonempty := nonempty_vertical_overlap_on_ampleFlag (C ↘ Spec (.of K)) b i hi hH flag hDim
    hI hHorizontal hSurj x hx
  have : Nonempty ((productFiber (C ↘ Spec (.of K)) b x hx).ker.comap D.subschemeι).subscheme := by
    rw [hD_eq]
    exact hNonempty
  exact classIntersectionNumber_pos_of_nonempty_cartier_overlap
    hD (isEffectiveCartier_ker_productFiber (C ↘ Spec (.of K)) b x hx) hDdim hProper

#print axioms positive_vertical_intersection_on_ampleFlag

#print axioms nonempty_vertical_overlap_on_ampleFlag

end
end GonalityDensity
