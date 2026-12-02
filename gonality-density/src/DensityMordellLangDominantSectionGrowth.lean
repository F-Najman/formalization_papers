import DensityMordellLangIndependentSectionGrowth
import DensityMordellLangSectionComparison
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import Mathlib.Order.Filter.Finite

/-!
# Section growth of a pullback along a dominant morphism

Affine Noether normalization gives the necessary independent ratios
on a nonempty chart of the target. Pullback injects these functions.
Clearing their denominators on the source and multiplying sections
gives an explicit positive lower bound in the dimension of the target.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u
set_option linter.style.haveILetI false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))]
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty affine open in an irreducible finite-type scheme inherits
a full-dimensional family of algebraically independent regular functions. -/
theorem exists_independent_functions_of_affineOpen
    [LocallyOfFiniteType (Y ↘ S)] [IrreducibleSpace Y]
    {d : ℕ} (hDim : topologicalKrullDim Y = (d : WithBot ℕ∞))
    (U : Y.Opens) (hAff : IsAffineOpen U) [Nonempty U] :
    letI : Algebra k Γ(Y, U) := ((Y.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
    ∃ a : Fin d → Γ(Y, U), AlgebraicIndependent k a := by
  letI : Algebra k Γ(Y, U) := ((Y.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  have hNontriv : Nontrivial Γ(Y, U) := Y.component_nontrivial U
  have hFT : Algebra.FiniteType k Γ(Y, U) := by
    have hFin := (Y ↘ S).finiteType_ΓSpecIso_inv_comp_appLE hAff
    rw [← Y.baseRingToStructurePresheaf_app_eq_appLE k U] at hFin
    exact hFin
  obtain ⟨m, g, hg, hG⟩ := exists_finite_inj_algHom_of_fg k Γ(Y, U)
  have h₁ := ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hg hG.to_isIntegral
  have h₂ : ringKrullDim Γ(Y, U) = topologicalKrullDim Y :=
    ((IsAffineOpen.isoSpec hAff).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)).symm.trans
      (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
        (Y ↘ S) U.isOpen.isOpenEmbedding_subtypeVal)
  have hmd : m = d := by
    have h : ((m : ℕ) : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
      rw [← hDim, ← h₂, h₁, Nat.card_fin]
    exact (Nat.cast_injective (R := WithBot ℕ∞)) h
  subst m
  let a (i : Fin d) := g (MvPolynomial.X i)
  have hEval : MvPolynomial.aeval a = g := MvPolynomial.algHom_ext fun i => by
    simp [a]
  exact ⟨a, algebraicIndependent_iff_injective_aeval.mpr (hEval.symm ▸ hg)⟩

private theorem eventually_exists_sectionRatio_eq_on
    [CompactSpace X] [QuasiSeparatedSpace X] (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) {U : X.Opens} (hU : U = L.obj.nonvanishingLocus s)
    (a : Γ(X, U)) : ∀ᶠ r in atTop, ∀ hr : 0 < r,
    ∃ v : Γ((TauCeti.tensorPow L r).obj, ⊤),
      sectionRatio (TauCeti.tensorPow L r) (linePowerSection L s r) v
        (hU.trans (nonvanishingLocus_linePowerSection L s hr).symm).le = a := by
  subst U
  exact eventually_exists_sectionRatio_eq L s a

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The pullback of an ample globally generated line by an over-field
scheme-theoretically dominant morphism has at least positive order-`d`
section growth, where `d` is the dimension of the irreducible target. -/
theorem exists_section_growth_pullback_of_dominant [Infinite k] [X.IsProjectiveOver k]
    [LocallyOfFiniteType (Y ↘ S)] [IrreducibleSpace Y]
    (f : X ⟶ Y) [f.IsOver S] [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    (d : ℕ) (hd : 0 < d) (hDim : topologicalKrullDim Y = (d : WithBot ℕ∞))
    (L : InvertibleSheaf Y) (hAmp : (LineBundleClass.mk L).IsAmple)
    (hGen : L.IsGloballyGenerated) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, C * (n : ℝ) ^ d ≤
      (lineBundleSectionFinrank k ((LineBundleClass.pullback f (LineBundleClass.mk L)) ^ n) : ℝ) := by
  have hCompact : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ S)
  have hQS : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ S)
  let x : Y := Classical.choice inferInstance
  obtain ⟨r, hr, M, hClass, s, hs, hAff⟩ := hAmp.exists_isAffineOpen_nonvanishingLocus x
  let V := M.obj.nonvanishingLocus s
  let U := f ⁻¹ᵁ V
  have hV : Nonempty V := ⟨⟨x, hs⟩⟩
  letI : Algebra k Γ(Y, V) := ((Y.baseRingToStructurePresheaf k).app (op V)).hom.toAlgebra
  letI : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  obtain ⟨a, ha⟩ := exists_independent_functions_of_affineOpen (k := k) hDim V hAff
  let F : Γ(Y, V) →ₐ[k] Γ(X, U) :=
    { toRingHom := (f.app V).hom
      commutes' := fun z => app_baseRingToStructurePresheaf k f V z }
  have hF : Function.Injective F := f.app_injective V
  let b (i : Fin d) := F (a i)
  have hb : AlgebraicIndependent k b := ha.map' (f := F) hF
  let M' := (InvertibleSheaf.pullback f).obj M
  let s' : Γ(M'.obj, (⊤ : X.Opens)) := f.pullbackSections M.obj ⊤ s
  have hLoc : M'.obj.nonvanishingLocus s' = U := f.nonvanishingLocus_pullbackSections s
  have hEach := Filter.eventually_all.mpr
    (fun i : Fin d => eventually_exists_sectionRatio_eq_on M' s' hLoc.symm (b i))
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.mp hEach
  let q := q₀ + 1
  have hq : 0 < q := Nat.succ_pos _
  let T := TauCeti.tensorPow M' q
  let t : Γ(T.obj, (⊤ : X.Opens)) := linePowerSection M' s' q
  have ht : T.obj.nonvanishingLocus t = U := (nonvanishingLocus_linePowerSection M' s' hq).trans hLoc
  have hChoice (i : Fin d) : ∃ v : Γ(T.obj, ⊤),
      sectionRatio T t v (U := U) ht.ge = b i :=
    hq₀ q (Nat.le_succ _) i hq
  choose v hv using hChoice
  have hInd : AlgebraicIndependent k (fun i => sectionRatio T t (v i) (U := U) ht.ge) := by
    simp only [hv]
    exact hb
  let A := LineBundleClass.pullback f (LineBundleClass.mk L)
  have hT : LineBundleClass.mk T = A ^ (r * q) := by
    rw [LineBundleClass.mk_tensorPow, ← LineBundleClass.pullback_mk, hClass,
      LineBundleClass.pullback_pow, ← pow_mul]
  let B := r * q * d
  have hB : 0 < B := Nat.mul_pos (Nat.mul_pos hr hq) hd
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  let C := (1 / (B : ℝ)) ^ d
  refine ⟨C, by positivity, B, fun n hn => ?_⟩
  let p := n / B
  have hp : 0 < p := Nat.div_pos hn hB
  have hSection₁ := pow_succ_le_sectionFinrank_of_independent_ratios T hd t v ht.ge p hp hInd
  rw [hT, ← pow_mul, ← mul_assoc] at hSection₁
  change (p + 1) ^ d ≤ lineBundleSectionFinrank k (A ^ (B * p)) at hSection₁
  have hN : B * p ≤ n := Nat.mul_div_le n B
  let K := (InvertibleSheaf.pullback f).obj L
  have hK : LineBundleClass.mk K = A := (LineBundleClass.pullback_mk f L).symm
  have hSection₂ := lineBundleSectionFinrank_le_of_globallyGenerated_twist (k := k)
    (A ^ (B * p)) (TauCeti.tensorPow K (n - B * p)) ((hGen.pullback f).tensorPow _)
  rw [LineBundleClass.mk_tensorPow, hK, ← pow_add, Nat.add_sub_of_le hN] at hSection₂
  have hpn : (n : ℝ) / (B : ℝ) ≤ (p + 1 : ℕ) := by
    apply (div_le_iff₀ hBR).mpr
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ n hB).le
  calc
    _ = ((n : ℝ) / (B : ℝ)) ^ d := by
      change (1 / (B : ℝ)) ^ d * (n : ℝ) ^ d = _
      rw [← mul_pow, one_div_mul_eq_div]
    _ ≤ (((p + 1 : ℕ) : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hpn _
    _ ≤ _ := by exact_mod_cast (hSection₁.trans hSection₂)

end
end GonalityDensity

#print axioms GonalityDensity.exists_independent_functions_of_affineOpen
#print axioms GonalityDensity.exists_section_growth_pullback_of_dominant
