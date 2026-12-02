import DensityMordellLangHypersurfaceDegree
import DensityMordellLangHighTwistRestriction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra TauCeti.AlgebraicGeometry.Scheme.Modules
open Polynomial

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {N : ℕ}
local notation "P" => Proj (homogeneousSubmodule k (Fin (N + 1) → k))
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- Sections on a closed subscheme have no larger eventual Hilbert function in
the given embedding's polarization. The estimate includes nonreduced subschemes. -/
theorem eventually_sectionFinrank_closedSubscheme_le
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver S] (I : X.IdealSheafData) :
    let L := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
    ∃ z : ℕ, ∀ m ≥ z, lineBundleSectionFinrank k ((LineBundleClass.pullback I.subschemeι L) ^ m) ≤
      lineBundleSectionFinrank k (L ^ m) := by
  let L := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (e ≫ projToSpec k _)
  have := isFiniteType_of_idealSheaf I
  obtain ⟨z, hz⟩ := e.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf I.sheaf
  refine ⟨z.toNat, fun m hm => ?_⟩
  let W := (InvertibleSheaf.pullback e).obj (projectiveTwistingLine k N m)
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj W
  let T := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
  have hT : T.ShortExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  have hprojX : X.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k e
  have hprojI : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have eW : W.obj ≅ (Scheme.Modules.pullback e).obj (Proj.twistingSheaf
      (homogeneousSubmodule k (Fin (N + 1) → k)) m) :=
    eqToIso (InvertibleSheaf.pullback_obj_obj e (projectiveTwistingLine k N m))
  have ev : T.X₁ ≅ I.sheaf ⊗ (Scheme.Modules.pullback e).obj (Proj.twistingSheaf
      (homogeneousSubmodule k (Fin (N + 1) → k)) m) :=
    (β_ E.obj I.sheaf) ≪≫ whiskerLeftIso _ eW
  have hvan : Subsingleton (Cohomology T.X₁ 1) :=
    (cohomologyBaseLinearEquivOfIso k ev 1).toEquiv.subsingleton_congr.mpr
      (hz m ((Int.self_le_toNat z).trans (by exact_mod_cast hm)) 1 one_pos)
  have hmid : FiniteDimensional k (Cohomology T.X₂ 0) :=
    (finiteDimensional_cohomology_congr k (ρ_ E.obj) 0).mpr
      (inferInstanceAs (FiniteDimensional k (Cohomology W.obj 0)))
  let g := cohomologyMapBaseLinear k X T.g 0
  have hg : Function.Surjective g := by
    simpa only [g, coe_cohomologyMapBaseLinear] using cohomologyMap_surjective hT 0 1 rfl hvan
  have h := LinearMap.finrank_le_finrank_of_surjective hg
  change Module.finrank k (Cohomology (E.obj ⊗ I.pushforwardSubscheme) 0) ≤
    Module.finrank k (Cohomology (E.obj ⊗ 𝟙_ X.Modules) 0) at h
  rw [finrank_cohomology_congr k (ρ_ E.obj) 0,
    finrank_cohomology_congr k (I.tensorPushforwardSubschemeIso E) 0,
    Scheme.Hom.finrank_cohomology_pushforward] at h
  have eI : ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj ≅
      ((InvertibleSheaf.pullback I.subschemeι).obj W).obj :=
    eqToIso (InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj I.subschemeι W)
  rw [finrank_cohomology_congr k eI 0] at h
  change Module.finrank k (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj W).obj 0) ≤
    Module.finrank k (Cohomology W.obj 0) at h
  rw [← lineBundleSectionFinrank_mk,
    ← lineBundleSectionFinrank_mk, ← LineBundleClass.pullback_mk] at h
  have hW : LineBundleClass.mk W = L ^ m := by
    rw [← LineBundleClass.pullback_mk, mk_projectiveTwistingLine,
      LineBundleClass.pullback_zpow, zpow_natCast]
  rw [hW, LineBundleClass.pullback_pow] at h
  exact h


set_option backward.isDefEq.respectTransparency false in
/-- A closed subscheme has no larger top Euler coefficient in a common
dimension bound, with the polarization pulled back from a fixed embedding. -/
theorem topEulerDegree_closedSubscheme_le [Infinite k]
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver S] (I : X.IdealSheafData)
    (d : ℕ) (hDim : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) :
    let L := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
    mixedDifference (eulerAt (k := k) (N := N))
      (List.replicate d (LineBundleClass.pullback I.subschemeι L)) 1 ≤
        mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d L) 1 := by
  let L := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
  let L' := LineBundleClass.pullback I.subschemeι L
  let e' := I.subschemeι ≫ e
  have : IsClosedImmersion e' := inferInstanceAs (IsClosedImmersion (I.subschemeι ≫ e))
  have : e'.IsOver S := inferInstanceAs ((I.subschemeι ≫ e).IsOver S)
  have hDim' : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞) := by
    rw [← topologicalKrullDim_range_of_isPreimmersion I.subschemeι]
    exact (topologicalKrullDim_subspace_le _ _).trans hDim
  obtain ⟨Q, hQ, hQE⟩ := exists_projectiveTwist_eulerPolynomial e d hDim
  obtain ⟨R, hR, hRE⟩ := exists_projectiveTwist_eulerPolynomial e' d hDim'
  change IsPowerEulerPolynomial (k := k) (N := N) L Q at hQE
  have hRC : IsPowerEulerPolynomial (k := k) (N := N) L' R := by
    simpa only [IsPowerEulerPolynomial, eulerAt, e', L', L, ← LineBundleClass.pullback_comp] using hRE
  obtain ⟨q, hq⟩ := exists_lineBundleSectionFinrank_eq_eulerCharBelow_projective_twist e
    (InvertibleSheaf.trivial X)
  obtain ⟨r, hr⟩ := exists_lineBundleSectionFinrank_eq_eulerCharBelow_projective_twist e'
    (InvertibleSheaf.trivial I.subscheme)
  obtain ⟨z, hz⟩ := eventually_sectionFinrank_closedSubscheme_le e I
  let t := max z (max q.toNat r.toNat)
  have hLead := coeff_le_of_eventually_eval_le (R.map (Rat.castHom ℝ)) (Q.map (Rat.castHom ℝ)) d
    (Polynomial.natDegree_map_le.trans hR) (Polynomial.natDegree_map_le.trans hQ) t (by
      intro m hm
      have hmt : q ≤ (m : ℤ) := (Int.self_le_toNat q).trans
        (by exact_mod_cast (show q.toNat ≤ m from (le_max_left _ _).trans ((le_max_right _ _).trans hm)))
      have hmtr : r ≤ (m : ℤ) := (Int.self_le_toNat r).trans
        (by exact_mod_cast (show r.toNat ≤ m from (le_max_right _ _).trans ((le_max_right _ _).trans hm)))
      have ha := hq m hmt
      have hb := hr m hmtr
      simp only [LineBundleClass.mk_trivial, one_mul, zpow_natCast] at ha
      simp only [LineBundleClass.mk_trivial, one_mul, zpow_natCast, e', ← LineBundleClass.pullback_comp] at hb
      have hQa := hQE (m : ℤ)
      have hRb := hRC (m : ℤ)
      simp only [Int.cast_natCast, zpow_natCast, eulerAt, L, L'] at hQa hRb
      rw [← ha, Int.cast_natCast] at hQa
      rw [← hb, Int.cast_natCast] at hRb
      rw [Polynomial.eval_map, Polynomial.eval_map]
      have hMap (p : Polynomial ℚ) : p.eval₂ (Rat.castHom ℝ) (m : ℝ) =
          ((p.eval (m : ℚ) : ℚ) : ℝ) := by
        simpa only [Polynomial.eval₂_id, RingHom.comp_id, map_natCast, Rat.coe_castHom] using
          (Polynomial.hom_eval₂ p (RingHom.id ℚ) (Rat.castHom ℝ) (m : ℚ)).symm
      rw [hMap, hMap, hQa, hRb]
      exact_mod_cast hz m ((le_max_left _ _).trans hm))
  simp only [Polynomial.coeff_map, Rat.coe_castHom] at hLead
  have hLeadQ : R.coeff d ≤ Q.coeff d := by exact_mod_cast hLead
  change mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d L') 1 ≤
    mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d L) 1
  apply (Int.cast_le (R := ℚ)).mp
  rw [cast_mixedEulerDifference_eq_factorial_mul_coeff R d hRC hR,
    cast_mixedEulerDifference_eq_factorial_mul_coeff Q d hQE hQ]
  exact mul_le_mul_of_nonneg_left hLeadQ (by positivity)


set_option backward.isDefEq.respectTransparency false in
/-- Hypersurface step in the degree induction. A closed component of a
degree-b effective cut has projective degree bounded by b times the old degree. -/
theorem topEulerDegree_component_of_hypersurface_le [Infinite k]
    (e : X ⟶ P) [IsClosedImmersion e] [e.IsOver S]
    (d b : ℕ) (hDim : topologicalKrullDim X ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hDimI : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞))
    (J : I.subscheme.IdealSheafData)
    (hClass : LineBundleClass.mk hI.toInvertibleSheaf =
      ((LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))) ^ b)⁻¹) :
    let L := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
    mixedDifference (eulerAt (k := k) (N := N))
      (List.replicate d (LineBundleClass.pullback J.subschemeι
        (LineBundleClass.pullback I.subschemeι L))) 1 ≤
      (b : ℤ) * mixedDifference (eulerAt (k := k) (N := N)) (List.replicate (d + 1) L) 1 := by
  let L := LineBundleClass.pullback e (LineBundleClass.mk (projectiveTwistingLine k N 1))
  let L' := LineBundleClass.pullback I.subschemeι L
  let e' := I.subschemeι ≫ e
  have : IsClosedImmersion e' := inferInstanceAs (IsClosedImmersion (I.subschemeι ≫ e))
  have : e'.IsOver S := inferInstanceAs ((I.subschemeι ≫ e).IsOver S)
  have hG : globallyGeneratedClass L :=
    globallyGeneratedClass_pullback e ⟨_, projectiveTwistingLine_globallyGenerated k N 1, rfl⟩
  obtain ⟨Q, H, hQ, hH, hc, hQE, hHE⟩ :=
    exists_hypersurface_eulerPolynomial_degree e d b hDim L hG I hI hClass
  have hEq : mixedDifference (eulerAt (k := k) (N := N)) (List.replicate d L') 1 =
      (b : ℤ) * mixedDifference (eulerAt (k := k) (N := N)) (List.replicate (d + 1) L) 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, cast_mixedEulerDifference_eq_factorial_mul_coeff H d hHE hH,
      cast_mixedEulerDifference_eq_factorial_mul_coeff Q (d + 1) hQE hQ, hc, Nat.factorial_succ]
    push_cast
    ring
  change mixedDifference (eulerAt (k := k) (N := N))
    (List.replicate d (LineBundleClass.pullback J.subschemeι L')) 1 ≤
      (b : ℤ) * mixedDifference (eulerAt (k := k) (N := N)) (List.replicate (d + 1) L) 1
  rw [← hEq]
  simpa only [e', L', L, ← LineBundleClass.pullback_comp] using
    topEulerDegree_closedSubscheme_le e' J d hDimI

end
end GonalityDensity

#print axioms GonalityDensity.eventually_sectionFinrank_closedSubscheme_le
#print axioms GonalityDensity.topEulerDegree_closedSubscheme_le
#print axioms GonalityDensity.topEulerDegree_component_of_hypersurface_le
