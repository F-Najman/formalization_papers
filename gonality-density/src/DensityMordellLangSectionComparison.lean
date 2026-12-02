import DensityMordellLangCartierSections
import DensityMordellLangRegularSections
import DensityMordellLangWeightedPolarization

/-!
# Comparing the sections on the Cartier cut in Rémond's estimate

A regularly generated complementary line bundle injects each mixed twist
on the Cartier cut into a pure power of the product polarization.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
variable [X.IsProjectiveOver k]

set_option backward.isDefEq.respectTransparency false in
/-- On a projective scheme, a globally generated twist cannot decrease
the dimension of the space of global sections, even on a nonreduced scheme. -/
theorem lineBundleSectionFinrank_le_of_globallyGenerated_twist
    (a : LineBundleClass X) (M : InvertibleSheaf X) (hGen : M.IsGloballyGenerated) :
    lineBundleSectionFinrank k a ≤ lineBundleSectionFinrank k (a * LineBundleClass.mk M) := by
  have hNoeth : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have hCompact : CompactSpace X :=
    QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  obtain ⟨s, hs⟩ := exists_mono_unit_of_globallyGenerated (k := k) M hGen
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  let T := (InvertibleSheaf.tensorRightDualEquivalence L).symm.functor
  have hsT : Mono (T.map s) := T.map_mono s
  let f : L.obj ⟶ (L.tensorProduct M).obj :=
    (λ_ L.obj).inv ≫ T.map s ≫ (β_ M.obj L.obj).hom ≫
      (InvertibleSheaf.tensorProductObjIso L M).inv
  have hf : Mono f := inferInstanceAs (Mono ((λ_ L.obj).inv ≫ T.map s ≫
    (β_ M.obj L.obj).hom ≫ (InvertibleSheaf.tensorProductObjIso L M).inv))
  let f₀ := cohomologyMapBaseLinear k X f 0
  have hInj : Function.Injective f₀ := by
    simpa only [f₀, coe_cohomologyMapBaseLinear] using cohomologyMap_injective f
  have hFin : FiniteDimensional k (Cohomology (L.tensorProduct M).obj 0) := inferInstance
  rw [← LineBundleClass.mk_tensorProduct, lineBundleSectionFinrank_mk,
    lineBundleSectionFinrank_mk]
  exact LinearMap.finrank_le_finrank_of_injective hInj

private theorem lineBundleSectionFinrank_le_of_pow_complement
    (A N : LineBundleClass X) (G : InvertibleSheaf X) (hG : G.IsGloballyGenerated)
    (hClass : LineBundleClass.mk G = N ^ 2 / A) (d b j : ℕ) (hj : j ≤ 2 * d + b) :
    lineBundleSectionFinrank k (A ^ d * N ^ b * (N⁻¹) ^ j) ≤
      lineBundleSectionFinrank k (N ^ (2 * d + b - j)) := by
  have h := lineBundleSectionFinrank_le_of_globallyGenerated_twist (k := k)
    (A ^ d * N ^ b * (N⁻¹) ^ j) (TauCeti.tensorPow G d) (hG.tensorPow d)
  rw [LineBundleClass.mk_tensorPow, hClass] at h
  refine h.trans_eq (congrArg (lineBundleSectionFinrank k) ?_)
  rw [div_pow]
  have hP : A ^ d * N ^ b * (N⁻¹) ^ j * ((N ^ 2) ^ d / A ^ d) =
      (N ^ 2) ^ d * N ^ b * (N⁻¹) ^ j := by
    rw [div_eq_mul_inv]
    calc
      _ = (A ^ d * (A ^ d)⁻¹) * ((N ^ 2) ^ d * N ^ b * (N⁻¹) ^ j) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel, one_mul]
  rw [hP, ← pow_mul, ← pow_add, inv_pow, ← div_eq_mul_inv]
  calc
    N ^ (2 * d + b) / N ^ j = (N ^ (2 * d + b - j) * N ^ j) / N ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    _ = _ := mul_div_cancel_right _ _

set_option backward.isDefEq.respectTransparency false in
/-- Rémond's geometric section comparison. The remainder is a sum of
dimensions of pure powers on one actual scheme-theoretic Cartier cut. -/
theorem lineBundleSectionFinrank_le_add_sum_pure_on_cartier
    (A N : LineBundleClass X) (M G : InvertibleSheaf X)
    (hN : M.IsGloballyGenerated) (hG : G.IsGloballyGenerated)
    (hM : LineBundleClass.mk M = N) (hC : LineBundleClass.mk G = N ^ 2 / A) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf = N⁻¹ ∧
      ∀ (d b c : ℕ), c ≤ 2 * d →
        lineBundleSectionFinrank k (A ^ d * N ^ b) ≤
          lineBundleSectionFinrank k (A ^ d / N ^ c) +
          ∑ j ∈ Finset.range (b + c), lineBundleSectionFinrank k
            ((LineBundleClass.pullback I.subschemeι N) ^ (2 * d + b - j)) := by
  have hNoeth : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have hCompact : CompactSpace X :=
    QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  obtain ⟨I, hI, hcI⟩ := exists_cartierIdeal_of_globallyGenerated (k := k) M hN
  rw [hM] at hcI
  refine ⟨I, hI, hcI, fun d b c hc => ?_⟩
  have hY : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  let p := LineBundleClass.pullbackHom I.subschemeι
  let GH := (InvertibleSheaf.pullback I.subschemeι).obj G
  have hGH : GH.IsGloballyGenerated := hG.pullback _
  have hClass : LineBundleClass.mk GH = (p N) ^ 2 / p A := by
    change p (LineBundleClass.mk G) = _
    rw [hC, map_div, map_pow]
  have h := lineBundleSectionFinrank_le_add_sum_cartier k I hI (A ^ d * N ^ b) (b + c)
  dsimp only at h
  simp only [hcI] at h
  have hTwist : A ^ d * N ^ b * (N⁻¹) ^ (b + c) = A ^ d / N ^ c := by
    rw [inv_pow, pow_add, mul_inv_rev, div_eq_mul_inv]
    group
  rw [hTwist] at h
  refine h.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun j hj => ?_)) _)
  change lineBundleSectionFinrank k (p (A ^ d * N ^ b * (N⁻¹) ^ j)) ≤
    lineBundleSectionFinrank k ((p N) ^ (2 * d + b - j))
  simp only [map_mul, map_pow, map_inv]
  have hj' := Finset.mem_range.mp hj
  exact lineBundleSectionFinrank_le_of_pow_complement (p A) (p N) GH hGH hClass d b j (by omega)

end
end GonalityDensity

#print axioms GonalityDensity.lineBundleSectionFinrank_le_of_globallyGenerated_twist
#print axioms GonalityDensity.lineBundleSectionFinrank_le_add_sum_pure_on_cartier
