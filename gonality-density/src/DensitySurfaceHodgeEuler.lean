import DensityWeightedEuler
import TauCeti.AlgebraicGeometry.CartierDivisor.Effectivity
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Serre
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# The Euler characteristic argument in the surface Hodge index theorem

The actual surface pairing gives an exact quadratic growth formula for the Euler
characteristics of positive and negative powers of a line bundle. Uniform
bounds on the zero-th and second cohomology of these powers imply nonpositive
self-intersection, without any hypothesis on their first cohomology.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (hdim : topologicalKrullDim X ≤ 2)

include hdim

/-- The second finite difference of the surface Euler characteristic of
powers of a line bundle is its self-intersection, with quadratic growth. -/
theorem eulerCharBelow_pow_add_inv_pow (L : LineBundleClass X) (n : ℕ) :
    LineBundleClass.eulerCharBelow k (L ^ n) 3 +
      LineBundleClass.eulerCharBelow k ((L ^ n)⁻¹) 3 =
        2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        (n : ℤ) ^ 2 * Chow.classIntersectionNumber k X L L := by
  let B := Chow.classIntersectionForm k hdim
  have h : Chow.classIntersectionNumber k X (L ^ n) ((L ^ n)⁻¹) =
      -((n : ℤ) ^ 2 * Chow.classIntersectionNumber k X L L) := by
    change B (n • Additive.ofMul L) (-(n • Additive.ofMul L)) = _
    simp only [← Nat.cast_smul_eq_nsmul ℤ, LinearMap.BilinForm.neg_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    change -((n : ℤ) * ((n : ℤ) * Chow.classIntersectionNumber k X L L)) = _
    ring
  rw [Chow.classIntersectionNumber_eq, inv_inv, inv_mul_cancel] at h
  linarith

/-- If Euler characteristics of all powers of a line bundle are bounded above,
its surface self-intersection is nonpositive. -/
theorem surface_self_intersection_nonpos_of_eulerCharBelow_bound (L : LineBundleClass X)
    (hB : ∃ C : ℤ, ∀ n : ℤ, LineBundleClass.eulerCharBelow k (L ^ n) 3 ≤ C) :
    Chow.classIntersectionNumber k X L L ≤ 0 := by
  obtain ⟨C, hC⟩ := hB
  let e := LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3
  by_contra! hpos
  have hpos' : 1 ≤ Chow.classIntersectionNumber k X L L := hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2 * C - 2 * e))
  have hn₁ : (1 : ℤ) ≤ n := le_of_lt ((le_max_left _ _).trans_lt hn)
  have hnsq : (n : ℤ) ≤ (n : ℤ) ^ 2 := by
    nlinarith
  have hquad := eulerCharBelow_pow_add_inv_pow k hdim L n
  have hposn := mul_le_mul_of_nonneg_left hpos' (sq_nonneg (n : ℤ))
  have h₁ : LineBundleClass.eulerCharBelow k (L ^ n) 3 ≤ C := by
    simpa only [zpow_natCast] using hC n
  have h₂ : LineBundleClass.eulerCharBelow k ((L ^ n)⁻¹) 3 ≤ C := by
    simpa only [zpow_neg, zpow_natCast] using hC (-(n : ℤ))
  have hlt : 2 * C - 2 * e < (n : ℤ) := (le_max_right _ _).trans_lt hn
  change _ = 2 * e + _ at hquad
  linarith

/-- The geometric Hodge-index problem on an integral Picard class reduces to a
uniform bound on the dimensions of its even-degree cohomology under powers. -/
theorem surface_self_intersection_nonpos_of_cohomology_bound (L : LineBundleClass X)
    (hB : ∃ C : ℕ, ∀ (n : ℤ) (E : InvertibleSheaf X), LineBundleClass.mk E = L ^ n →
      Module.finrank k (Cohomology E.obj 0) + Module.finrank k (Cohomology E.obj 2) ≤ C) :
    Chow.classIntersectionNumber k X L L ≤ 0 := by
  obtain ⟨C, hC⟩ := hB
  apply surface_self_intersection_nonpos_of_eulerCharBelow_bound k hdim L
  refine ⟨C, fun n ↦ ?_⟩
  obtain ⟨E, he⟩ := LineBundleClass.mk_surjective (L ^ n)
  rw [← he, LineBundleClass.eulerCharBelow_mk,
    show 3 = 2 + 1 from rfl, eulerCharBelow_succ, eulerCharBelow_two]
  have h := hC n E he
  simp only [show (-1 : ℤ) ^ 2 = 1 by norm_num, one_mul]
  have hh : (Module.finrank k (Cohomology E.obj 0) : ℤ) +
      Module.finrank k (Cohomology E.obj 2) ≤ C := by exact_mod_cast h
  have hN : (0 : ℤ) ≤ Module.finrank k (Cohomology E.obj 1) := Int.natCast_nonneg _
  omega

section Ample

open TauCeti
open Scheme.IdealSheafData

variable [IsNoetherian X] (hX : topologicalKrullDim X = 2)

include hX in
private theorem prime_class_intersection_pos (H : LineBundleClass X) (hH : H.IsAmple)
    (x : CodimensionOnePoint X) :
    0 < Chow.classIntersectionNumber k X
      (LineBundleClass.mk (isEffectiveCartier_vanishingIdeal_closure_singleton
        x.property).toInvertibleSheaf)⁻¹ H := by
  let I := vanishingIdeal (⟨closure {(x : X)}, isClosed_closure⟩ : Closeds X)
  let hI : I.IsEffectiveCartier := isEffectiveCartier_vanishingIdeal_closure_singleton x.property
  have heq : topologicalKrullDim I.subscheme = Order.height (x : X) := by
    rw [← topologicalKrullDim_range_of_isPreimmersion I.subschemeι,
      range_subschemeι, coe_support_vanishingIdeal]
    exact (height_eq_topologicalKrullDim_closure_singleton (x : X)).symm
  have hdimI : topologicalKrullDim I.subscheme ≤ 1 := by
    rw [← topologicalKrullDim_range_of_isPreimmersion I.subschemeι,
      range_subschemeι, coe_support_vanishingIdeal]
    refine topologicalKrullDim_closure_singleton_le_of_not_isMax (d := 1) ?_ ?_
    · intro y
      exact WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim y).trans hdim)
    · exact Order.coheight_ne_zero.mp (by simp [x.property])
  have : Nontrivial I.subscheme := by
    by_contra! h
    have hz : topologicalKrullDim I.subscheme ≤ 0 :=
      topologicalKrullDim_zero_of_discreteTopology _
    have hh := coheight_add_height_eq_topologicalKrullDim k (x : X)
    rw [x.property, ← heq, hX] at hh
    change (1 : WithBot ℕ∞) + topologicalKrullDim I.subscheme = 2 at hh
    have hle : (2 : WithBot ℕ∞) ≤ 1 := calc
      2 = 1 + topologicalKrullDim I.subscheme := hh.symm
      _ ≤ 1 + 0 := add_le_add le_rfl hz
      _ = 1 := add_zero _
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) hle
  have : IsProper (I.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (I.subschemeι ≫ (X ↘ Spec (.of k))))
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdimI
  change 0 < Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ H
  rw [Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdimI,
    LineBundleClass.intersectionNumber_def]
  exact (hH.pullback I.subschemeι).eulerDegree_pos k

include hX in
/-- An ample line bundle intersects every nonzero effective Weil divisor on a
normal locally factorial projective surface positively. -/
theorem ample_intersection_pos_of_effective_weil
    (H : LineBundleClass X) (hH : H.IsAmple)
    (D : SchemeWeilDivisor X) (heff : 0 ≤ D) (hne : D ≠ 0) :
    0 < Chow.classIntersectionNumber k X
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul H := by
  let F : SchemeWeilDivisor X →+ ℤ :=
    ((Chow.classIntersectionForm k hdim).flip (Additive.ofMul H)).toAddMonoidHom.comp
      (Scheme.CartierDivisor.weilToLineBundleClassHom X)
  change 0 < F D
  have hprime (i : CodimensionOnePoint X) : 0 < F (Finsupp.single i 1) := by
    change 0 < Chow.classIntersectionNumber k X
      (Scheme.CartierDivisor.weilToLineBundleClassHom X (Finsupp.single i 1)).toMul H
    rw [Scheme.CartierDivisor.weilToLineBundleClassHom_single, one_smul, toMul_ofMul]
    exact prime_class_intersection_pos k hdim hX H hH i
  have hscale (i : CodimensionOnePoint X) : F (Finsupp.single i (D i)) =
      D i * F (Finsupp.single i 1) := by
    rw [show Finsupp.single i (D i) = (D i) • Finsupp.single i (1 : ℤ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
  have hsum : F D = ∑ i ∈ D.support, F (Finsupp.single i (D i)) := by
    calc
      F D = F (D.sum Finsupp.single) := congrArg F (Finsupp.sum_single D).symm
      _ = _ := by simp [Finsupp.sum]
  rw [hsum]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  apply Finset.sum_pos'
  · intro j _
    rw [hscale]
    exact mul_nonneg (WeilDivisor.coeff_nonneg heff j) (hprime j).le
  · refine ⟨i, hi, ?_⟩
    rw [hscale]
    exact mul_pos (lt_of_le_of_ne (WeilDivisor.coeff_nonneg heff i)
      (Finsupp.mem_support_iff.mp hi).symm) (hprime i)

include hX in
/-- The zero-th cohomology term in Hodge index is uniformly bounded for the
powers of a class orthogonal to an ample class. A nonzero section in any such
power forces that power to be trivial. -/
theorem finrank_cohomology_zero_le_of_intersection_zero
    [IsNormalScheme X] (H : LineBundleClass X) (hH : H.IsAmple) (L : InvertibleSheaf X)
    (horth : Chow.classIntersectionNumber k X (LineBundleClass.mk L) H = 0) :
    Module.finrank k (Cohomology L.obj 0) ≤
      Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) := by
  by_cases htriv : LineBundleClass.mk L = 1
  · rw [← LineBundleClass.mk_trivial] at htriv
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp htriv
    exact (finrank_cohomology_congr k e 0).le
  · suffices h : ∀ s : Γ(L.obj, ⊤), s = 0 by
      have hs : Subsingleton Γ(L.obj, ⊤) := ⟨fun a b ↦ (h a).trans (h b).symm⟩
      rw [finrank_cohomology_zero_eq_finrank_globalSections, Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
    intro s
    by_contra hs
    obtain ⟨I, hI, hclass⟩ := L.exists_isEffectiveCartier_of_ne_zero s hs
    let D := Scheme.CartierDivisor.ofEffectiveCartier hI
    have hD : D.toLineBundleClass = LineBundleClass.mk L := by
      rw [Scheme.CartierDivisor.toLineBundleClass_ofEffectiveCartier, hclass, inv_inv]
    have heff : 0 ≤ D.toWeilDivisor :=
      (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg D).mp
        (Scheme.CartierDivisor.isEffective_ofEffectiveCartier hI)
    have hne : D.toWeilDivisor ≠ 0 := by
      intro h
      have he := Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor D
      rw [h, map_zero, hD] at he
      exact htriv (congrArg Additive.toMul he.symm)
    have hpos := ample_intersection_pos_of_effective_weil k hdim hX H hH D.toWeilDivisor heff hne
    rw [Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor, toMul_ofMul,
      hD, horth] at hpos
    exact (lt_irrefl _ hpos)

end Ample

section CohomologyTwist

open MonoidalCategory
open Scheme.IdealSheafData

/-- Cohomology dimension as an invariant of the line-bundle class. -/
def lineBundleCohomologyRank (L : LineBundleClass X) (i : ℕ) : ℕ :=
  LineBundleClass.lift (fun E ↦ Module.finrank k (Cohomology E.obj i))
    (fun _ _ h ↦ by
      obtain ⟨e⟩ := h
      exact finrank_cohomology_congr k e i) L

omit [X.IsProjectiveOver k] [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] hdim in
@[simp]
theorem lineBundleCohomologyRank_mk (E : InvertibleSheaf X) (i : ℕ) :
    lineBundleCohomologyRank k (LineBundleClass.mk E) i =
      Module.finrank k (Cohomology E.obj i) := by
  simp [lineBundleCohomologyRank]

omit [X.IsProjectiveOver k] [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] hdim in
private theorem finrank_cohomology_two_le_of_exact
    {S : CategoryTheory.ShortComplex X.Modules} (hS : S.ShortExact)
    [FiniteDimensional k (Cohomology S.X₁ 2)] [FiniteDimensional k (Cohomology S.X₂ 2)]
    [FiniteDimensional k (Cohomology S.X₃ 1)] :
    Module.finrank k (Cohomology S.X₁ 2) ≤ Module.finrank k (Cohomology S.X₂ 2) +
      Module.finrank k (Cohomology S.X₃ 1) := by
  let f := cohomologyMapBaseLinear k X S.f 2
  let d := cohomologyδBaseLinear k X hS 1 2 rfl
  have hex : Function.Exact d f := by
    simpa only [f, d, coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear] using
      exact_cohomologyδ_cohomologyMap hS 1 2 rfl
  rw [← LinearMap.finrank_range_add_finrank_ker f, hex.linearMap_ker_eq]
  exact add_le_add (Submodule.finrank_le _) (LinearMap.finrank_range_le d)

set_option backward.isDefEq.respectTransparency.types false in
omit [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] hdim in
/-- Twisting down by an effective Cartier divisor increases the second
cohomology dimension by at most the first cohomology on that Cartier divisor. -/
theorem second_cohomologyRank_cartier_le {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (L : LineBundleClass X) :
    lineBundleCohomologyRank k (L * LineBundleClass.mk hI.toInvertibleSheaf) 2 ≤
      lineBundleCohomologyRank k L 2 +
        lineBundleCohomologyRank k (LineBundleClass.pullback I.subschemeι L) 1 := by
  let : I.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  obtain ⟨E, rfl⟩ := LineBundleClass.mk_surjective L
  let F := (InvertibleSheaf.toFiniteLocallyFree X).obj E
  let e := InvertibleSheaf.tensorProductObjIso E hI.toInvertibleSheaf ≪≫
    whiskerLeftIso E.obj (eqToIso hI.toInvertibleSheaf_obj)
  let S := (CategoryTheory.ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  have hcoh : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  have h1 : FiniteDimensional k (Cohomology S.X₁ 2) :=
    (finiteDimensional_cohomology_congr k e 2).mp inferInstance
  have h2 : FiniteDimensional k (Cohomology S.X₂ 2) :=
    (finiteDimensional_cohomology_congr k (ρ_ E.obj) 2).mpr inferInstance
  have hFE : ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj F).obj =
      ((InvertibleSheaf.pullback I.subschemeι).obj E).obj :=
    InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj I.subschemeι E
  have h3 : FiniteDimensional k (Cohomology S.X₃ 1) :=
    (I.finiteDimensional_cohomology_tensor_pushforwardSubscheme_iff k F 1).mpr (by
      rw [hFE]
      infer_instance)
  have h := @finrank_cohomology_two_le_of_exact k _ X _ S hcoh h1 h2 h3
  change Module.finrank k (Cohomology (E.obj ⊗ I.sheaf) 2) ≤
    Module.finrank k (Cohomology (E.obj ⊗ 𝟙_ X.Modules) 2) +
      Module.finrank k (Cohomology (E.obj ⊗ I.pushforwardSubscheme) 1) at h
  have hPush : Module.finrank k (Cohomology (E.obj ⊗ I.pushforwardSubscheme) 1) =
      Module.finrank k (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj E).obj 1) := by
    change Module.finrank k (Cohomology (F.obj ⊗ I.pushforwardSubscheme) 1) = _
    rw [finrank_cohomology_congr k (I.tensorPushforwardSubschemeIso F) 1,
      Scheme.Hom.finrank_cohomology_pushforward I.subschemeι k, hFE]
  rw [← finrank_cohomology_congr k e 2, finrank_cohomology_congr k (ρ_ E.obj) 2, hPush] at h
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk]
  simpa only [lineBundleCohomologyRank_mk] using h

set_option backward.isDefEq.respectTransparency.types false in
omit [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] hdim in
/-- Twisting down by an effective Cartier divisor cannot increase global sections. -/
theorem zeroth_cohomologyRank_cartier_le {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (L : LineBundleClass X) :
    lineBundleCohomologyRank k (L * LineBundleClass.mk hI.toInvertibleSheaf) 0 ≤
      lineBundleCohomologyRank k L 0 := by
  obtain ⟨E, rfl⟩ := LineBundleClass.mk_surjective L
  let e := InvertibleSheaf.tensorProductObjIso E hI.toInvertibleSheaf ≪≫
    whiskerLeftIso E.obj (eqToIso hI.toInvertibleSheaf_obj)
  let S := (CategoryTheory.ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  have hcoh : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  have h2 : FiniteDimensional k (Cohomology S.X₂ 0) :=
    (finiteDimensional_cohomology_congr k (ρ_ E.obj) 0).mpr inferInstance
  have : Mono S.f := hcoh.mono_f
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := cohomologyMapBaseLinear k X S.f 0) (cohomologyMap_injective S.f)
  change Module.finrank k (Cohomology (E.obj ⊗ I.sheaf) 0) ≤
    Module.finrank k (Cohomology (E.obj ⊗ 𝟙_ X.Modules) 0) at h
  rw [← finrank_cohomology_congr k e 0, finrank_cohomology_congr k (ρ_ E.obj) 0] at h
  simp only [← LineBundleClass.mk_tensorProduct, lineBundleCohomologyRank_mk]
  exact h

omit hdim in
private theorem first_term_le_mul_of_eventually_zero (a b : ℕ → ℕ) (N C : ℕ)
    (hstep : ∀ i, a i ≤ a (i + 1) + b i) (hb : ∀ i, b i ≤ C)
    (hbzero : ∀ i ≥ N, b i = 0) (hazero : ∀ᶠ i in Filter.atTop, a i = 0) :
    a 0 ≤ N * C := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hazero
  have hmono : ∀ i ≥ N, a i ≤ a (i + 1) := fun i hi ↦ by
    simpa only [hbzero i hi, add_zero] using hstep i
  have hz : a N = 0 := by
    have hnj (j : ℕ) (hle : N ≤ j) : a N ≤ a j := by
      induction j, hle using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih => exact ih.trans (hmono i hi)
    exact Nat.eq_zero_of_le_zero (hM (max M N) (le_max_left _ _) ▸ hnj _ (le_max_right _ _))
  have hbound : ∀ j, a 0 ≤ a j + j * C := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hle := hstep j
      have hh := hb j
      rw [Nat.succ_mul]
      omega
  simpa only [hz, zero_add] using hbound N

omit [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] hdim in
/-- Uniform bounds and high-degree vanishing for the first cohomology on one
fixed Cartier cut, together with eventual Serre vanishing on the surface,
bound its second cohomology uniformly under twisting. -/
theorem second_cohomologyRank_le_of_cartier_cut {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (L : LineBundleClass X) (N C : ℕ)
    (hSerre : ∀ᶠ m : ℕ in Filter.atTop,
      lineBundleCohomologyRank k (L * ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) ^ m) 2 = 0)
    (hBound : ∀ m : ℕ, lineBundleCohomologyRank k (LineBundleClass.pullback I.subschemeι
        (L * ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) ^ (m + 1))) 1 ≤ C)
    (hVan : ∀ m : ℕ, N ≤ m → lineBundleCohomologyRank k
      (LineBundleClass.pullback I.subschemeι
        (L * ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) ^ (m + 1))) 1 = 0) :
    lineBundleCohomologyRank k L 2 ≤ N * C := by
  let H := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  let a (i : ℕ) := lineBundleCohomologyRank k (L * H ^ i) 2
  let b (i : ℕ) := lineBundleCohomologyRank k (LineBundleClass.pullback I.subschemeι
    (L * H ^ (i + 1))) 1
  have hs (i : ℕ) : a i ≤ a (i + 1) + b i := by
    have h := second_cohomologyRank_cartier_le k hI (L * H ^ (i + 1))
    have heq : (L * H ^ (i + 1)) * LineBundleClass.mk hI.toInvertibleSheaf = L * H ^ i := by
      rw [pow_succ, mul_assoc, mul_assoc,
        show H * LineBundleClass.mk hI.toInvertibleSheaf = 1 from inv_mul_cancel _, mul_one]
    rw [heq] at h
    exact h
  simpa [a] using first_term_le_mul_of_eventually_zero a b N C hs hBound hVan hSerre

end CohomologyTwist

section CurveCohomology

variable {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsProjectiveOver k] [IsIntegral C]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]

omit [IsIntegral C] hdim in
theorem curve_first_cohomologyRank_eq_zero_of_high_degree (L : LineBundleClass C)
    (hL : 2 * (lineBundleCohomologyRank k (1 : LineBundleClass C) 1 : ℤ) - 2 <
      LineBundleClass.eulerDegree k L) :
    lineBundleCohomologyRank k L 1 = 0 := by
  obtain ⟨E, rfl⟩ := LineBundleClass.mk_surjective L
  rw [← LineBundleClass.mk_trivial, lineBundleCohomologyRank_mk, LineBundleClass.eulerDegree_mk] at hL
  have := E.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree hL
  rw [lineBundleCohomologyRank_mk, Module.finrank_zero_of_subsingleton]

omit hdim in
/-- On a smooth geometrically connected projective curve, first cohomology is
uniformly bounded among line bundles of nonnegative degree. -/
theorem exists_bound_curve_first_cohomologyRank_of_eulerDegree_nonneg
    (H : LineBundleClass C) (hH : 0 < LineBundleClass.eulerDegree k H) :
    ∃ B : ℕ, ∀ L : LineBundleClass C, 0 ≤ LineBundleClass.eulerDegree k L →
      lineBundleCohomologyRank k L 1 ≤ B := by
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral (C ↘ Spec (.of k)) := inferInstance
  let g : ℕ := Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1)
  have hg₀ : (0 : ℤ) ≤ g := Int.natCast_nonneg _
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (g : ℤ) + 1)
  let A := H ^ m
  have hA : 2 * (g : ℤ) + 1 < LineBundleClass.eulerDegree k A := by
    change _ < LineBundleClass.eulerDegree k (H ^ m)
    rw [LineBundleClass.eulerDegree_pow_of_isIntegral]
    have ht : (1 : ℤ) ≤ LineBundleClass.eulerDegree k H := hH
    exact hm.trans_le (le_mul_of_one_le_right (Int.natCast_nonneg _) ht)
  obtain ⟨P, hP⟩ := LineBundleClass.mk_surjective A
  have hPdeg : P.eulerDegree k = LineBundleClass.eulerDegree k A := by rw [← hP, LineBundleClass.eulerDegree_mk]
  have hP₀ := P.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth
    (show 2 * (g : ℤ) - 2 < P.eulerDegree k by rw [hPdeg]; omega)
  have hp0 : 0 < Module.finrank k (Cohomology P.obj 0) := by
    rw [hPdeg] at hP₀
    omega
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at hp0
  obtain ⟨s, hs⟩ : ∃ s : Γ(P.obj, ⊤), s ≠ 0 := by
    by_contra! h
    have : Subsingleton Γ(P.obj, ⊤) := ⟨fun x y ↦ (h x).trans (h y).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at hp0
    exact (lt_irrefl _ hp0)
  obtain ⟨I, hI, hIclass⟩ := P.exists_isEffectiveCartier_of_ne_zero s hs
  have hIC : LineBundleClass.mk hI.toInvertibleSheaf = A⁻¹ := hIclass.trans (congrArg Inv.inv hP)
  have hχ₀ := finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral k (X := C)
  let B := (LineBundleClass.eulerDegree k A).toNat
  refine ⟨B, ?_⟩
  intro L hdeg
  have hmono := zeroth_cohomologyRank_cartier_le k hI (L * A)
  rw [hIC, mul_inv_cancel_right] at hmono
  obtain ⟨R, hR⟩ := LineBundleClass.mk_surjective (L * A)
  obtain ⟨E, hE⟩ := LineBundleClass.mk_surjective L
  have hRdeg : R.eulerDegree k = LineBundleClass.eulerDegree k L +
      LineBundleClass.eulerDegree k A := by
    rw [← LineBundleClass.eulerDegree_mk, hR, LineBundleClass.eulerDegree_mul_of_isIntegral]
  have hR₀ := R.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth
    (show 2 * (g : ℤ) - 2 < R.eulerDegree k by rw [hRdeg]; omega)
  rw [← hR, ← hE, lineBundleCohomologyRank_mk, lineBundleCohomologyRank_mk] at hmono
  have hEdeg := E.eulerDegree_eq_finrank_sub k
  rw [hχ₀, ← LineBundleClass.eulerDegree_mk, hE] at hEdeg
  have hBound₀ : (0 : ℤ) ≤ LineBundleClass.eulerDegree k A := by omega
  change lineBundleCohomologyRank k L 1 ≤ (LineBundleClass.eulerDegree k A).toNat
  rw [← hE, lineBundleCohomologyRank_mk]
  have hB : ((LineBundleClass.eulerDegree k A).toNat : ℤ) = LineBundleClass.eulerDegree k A :=
    Int.toNat_of_nonneg hBound₀
  rw [hRdeg] at hR₀
  omega

end CurveCohomology

section ProjectiveTwist

open MonoidalCategory
open TauCeti

variable (M : Type u) [AddCommMonoid M] [Module k M] [Module.Finite k M]

local notation "ProjSym" => Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)

/-- The actual twisting line bundle on the projective spectrum of a symmetric algebra. -/
def symmetricProjectiveTwistingLine (n : ℤ) : InvertibleSheaf ProjSym :=
  ⟨Proj.twistingSheaf _ n, inferInstance⟩

omit [Module.Finite k M] hdim in
theorem projectiveTwistingLine_class (n : ℤ) :
    LineBundleClass.mk (symmetricProjectiveTwistingLine k M n) =
      LineBundleClass.mk (symmetricProjectiveTwistingLine k M 1) ^ n :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow (_root_.SymmetricAlgebra.ι k M)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M)
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M id (by simp)) n

set_option backward.isDefEq.respectTransparency.types false in
omit [X.IsProjectiveOver k] [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] hdim in
/-- Serre vanishing for tensor powers of the actual pulled-back projective
polarization, expressed on line-bundle classes. -/
theorem lineBundleCohomologyRank_eventually_zero_projective_twist
    (j : X ⟶ ProjSym) [IsClosedImmersion j] (L : LineBundleClass X) (q : ℕ) (hq : 0 < q) :
    ∀ᶠ n : ℕ in Filter.atTop, lineBundleCohomologyRank k
      (L * (LineBundleClass.pullback j (LineBundleClass.mk (symmetricProjectiveTwistingLine k M 1))) ^ n) q =
        0 := by
  obtain ⟨E, rfl⟩ := LineBundleClass.mk_surjective L
  obtain ⟨m, hm⟩ := j.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf E.obj
  refine Filter.eventually_atTop.mpr ⟨m.toNat, fun n hn ↦ ?_⟩
  have hv := hm (n : ℤ) (by omega) q hq
  let T := (InvertibleSheaf.pullback j).obj (symmetricProjectiveTwistingLine k M n)
  have hT : LineBundleClass.mk T =
      (LineBundleClass.pullback j (LineBundleClass.mk (symmetricProjectiveTwistingLine k M 1))) ^ n := by
    change LineBundleClass.mk ((InvertibleSheaf.pullback j).obj (symmetricProjectiveTwistingLine k M n)) = _
    rw [← LineBundleClass.pullback_mk, projectiveTwistingLine_class, zpow_natCast,
      LineBundleClass.pullback_pow]
  have he : Subsingleton (Cohomology (E.tensorProduct T).obj q) :=
    (subsingleton_cohomology_congr (E.tensorProductObjIso T) q).mpr (by
      change Subsingleton (Cohomology (E.obj ⊗
        ((InvertibleSheaf.pullback j).obj (symmetricProjectiveTwistingLine k M n)).obj) q)
      exact hv)
  rw [← hT, ← LineBundleClass.mk_tensorProduct, lineBundleCohomologyRank_mk,
    Module.finrank_zero_of_subsingleton]

end ProjectiveTwist

section Hodge

open TauCeti
open Scheme.IdealSheafData

variable [IsNoetherian X] [IsNormalScheme X] (hX : topologicalKrullDim X = 2)

include hX in
/-- Surface Hodge nonpositivity computed using a smooth, geometrically
connected Cartier section of a very ample polarization. -/
theorem surface_hodge_nonpos_of_smooth_hyperplane
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k))]
    [GeometricallyConnected (I.subscheme ↘ Spec (.of k))]
    (M : Type u) [AddCommMonoid M] [Module k M] [Module.Finite k M]
    (j : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)) [IsClosedImmersion j]
    (hIclass : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      LineBundleClass.pullback j (LineBundleClass.mk (symmetricProjectiveTwistingLine k M 1)))
    (L : LineBundleClass X)
    (hOrth : Chow.classIntersectionNumber k X L (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 0) :
    Chow.classIntersectionNumber k X L L ≤ 0 := by
  let H := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  let : I.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  let C := I.subscheme
  have : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper (I.subscheme ↘ Spec (.of k)))
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral (C ↘ Spec (.of k)) := inferInstance
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of k))
  have hdimC : topologicalKrullDim C = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of k))
  have : C.IsCurveOver k := ⟨hdimC⟩
  have : Nontrivial C := Scheme.IsCurveOver.nontrivial k C
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdimC.le
  have hAmple : H.IsAmple := by
    change ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹).IsAmple
    rw [hIclass]
    exact (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k M (by decide : 0 < (1 : ℕ))).pullback j
  let A := LineBundleClass.pullback I.subschemeι H
  have hA : 0 < LineBundleClass.eulerDegree k A := (hAmple.pullback I.subschemeι).eulerDegree_pos k
  have hLd : LineBundleClass.eulerDegree k (LineBundleClass.pullback I.subschemeι L) = 0 := by
    have h := Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdimC.le L
    rw [LineBundleClass.intersectionNumber_def, Chow.classIntersectionNumber_comm, hOrth] at h
    exact h.symm
  obtain ⟨B, hB⟩ := exists_bound_curve_first_cohomologyRank_of_eulerDegree_nonneg k A hA
  let N := 2 * lineBundleCohomologyRank k (1 : LineBundleClass C) 1 + 1
  let B₀ := Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0)
  apply surface_self_intersection_nonpos_of_cohomology_bound k hdim L
  refine ⟨B₀ + N * B, fun n E hE ↦ ?_⟩
  have hP : Chow.classIntersectionNumber k X (L ^ n) H = 0 := by
    let P := (Chow.classIntersectionForm k hdim).flip (Additive.ofMul H)
    change P (n • Additive.ofMul L) = 0
    have h₀ : P (Additive.ofMul L) = 0 := hOrth
    rw [map_zsmul, h₀, smul_zero]
  have hz := finrank_cohomology_zero_le_of_intersection_zero k hdim hX H hAmple E
    (by rw [hE]; exact hP)
  have hdeg (m : ℕ) : LineBundleClass.eulerDegree k
      (LineBundleClass.pullback I.subschemeι (L ^ n * H ^ (m + 1))) =
        (m + 1 : ℕ) * LineBundleClass.eulerDegree k A := by
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_zpow, LineBundleClass.pullback_pow,
      LineBundleClass.eulerDegree_mul_of_isIntegral, LineBundleClass.eulerDegree_zpow_of_isIntegral,
      hLd, mul_zero, zero_add, LineBundleClass.eulerDegree_pow_of_isIntegral]
  have hSerre := lineBundleCohomologyRank_eventually_zero_projective_twist k M j (L ^ n) 2 (by decide)
  rw [← hIclass] at hSerre
  have htwo := second_cohomologyRank_le_of_cartier_cut k hI (L ^ n) N B hSerre
    (fun m ↦ hB _ (by rw [hdeg]; positivity))
    (fun m hm ↦ curve_first_cohomologyRank_eq_zero_of_high_degree k _ (by
      rw [hdeg]
      have h₁ : (1 : ℤ) ≤ LineBundleClass.eulerDegree k A := hA
      have hb : ((m + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * LineBundleClass.eulerDegree k A :=
        le_mul_of_one_le_right (Int.natCast_nonneg _) h₁
      dsimp only [N] at hm
      omega))
  rw [← hE, lineBundleCohomologyRank_mk] at htwo
  exact add_le_add hz htwo

end Hodge

#print axioms eulerCharBelow_pow_add_inv_pow
#print axioms surface_self_intersection_nonpos_of_eulerCharBelow_bound
#print axioms surface_self_intersection_nonpos_of_cohomology_bound
#print axioms ample_intersection_pos_of_effective_weil
#print axioms finrank_cohomology_zero_le_of_intersection_zero
#print axioms second_cohomologyRank_cartier_le
#print axioms second_cohomologyRank_le_of_cartier_cut
#print axioms zeroth_cohomologyRank_cartier_le
#print axioms curve_first_cohomologyRank_eq_zero_of_high_degree
#print axioms exists_bound_curve_first_cohomologyRank_of_eulerDegree_nonneg
#print axioms lineBundleCohomologyRank_eventually_zero_projective_twist
#print axioms surface_hodge_nonpos_of_smooth_hyperplane

end
end GonalityDensity
