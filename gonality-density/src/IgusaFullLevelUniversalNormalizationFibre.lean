import IgusaFullLevelUniversalNormalizationComparison

/-!
# A regular interior branch survives proper normalization unchanged
-/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace IgusaFullLevelUniversal

noncomputable section

universe u

section RegularPoint

variable {K : Type u} [Field K] [PerfectField K] {X : Scheme.{u}} [IsIntegral X]
  (m : X ⟶ Spec (.of K)) [LocallyOfFiniteType m]

private abbrev ν : (X.fromSpecStalk (genericPoint X)).normalization ⟶ X :=
  (X.fromSpecStalk (genericPoint X)).fromNormalization

include m in
/-- In a neighborhood of a regular point the normalization in the same function field
is an isomorphism. -/
theorem normalization_isIso_near_regular (x : X) [IsRegularLocalRing (X.presheaf.stalk x)] :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ IsIso (ν (X := X) ∣_ U) := by
  have hx : x ∈ m.smoothLocus := m.mem_smoothLocus_of_isRegularLocalRing_stalk
  obtain ⟨U, hU, hxU, hUm⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let j : U.toScheme ⟶ m.smoothLocus.toScheme := X.homOfLE hUm
  have hj : j ≫ m.smoothLocus.ι = U.ι := Scheme.homOfLE_ι X hUm
  have : Smooth (m.smoothLocus.ι ≫ m) := m.smooth_smoothLocus_ι_comp
  have : IsOpenImmersion j := by
    have : IsOpenImmersion (j ≫ m.smoothLocus.ι) := hj.symm ▸ inferInstanceAs (IsOpenImmersion U.ι)
    exact IsOpenImmersion.of_comp j m.smoothLocus.ι
  have : Smooth (U.ι ≫ m) := by
    rw [← hj, Category.assoc]
    infer_instance
  have : IsRegular U.toScheme := IsRegular.of_smooth (U.ι ≫ m)
  have : IsIntegrallyClosed Γ(X, U) := hU.isIntegrallyClosed_iff_forall_stalk.mpr (by
    intro t ht
    let t' : U.toScheme := ⟨t, ht⟩
    have hiso : IsIso (U.ι.stalkMap t') := (IsOpenImmersion.iff_isIso_stalkMap.mp
      (inferInstanceAs (IsOpenImmersion U.ι))).2 t'
    let e := (@asIso _ _ _ _ (U.ι.stalkMap t') hiso).commRingCatIsoToRingEquiv
    have : IsIntegrallyClosed (U.toScheme.presheaf.stalk t') := inferInstance
    exact IsIntegrallyClosed.of_equiv e.symm)
  exact ⟨U, hU, hxU, isIso_morphismRestrict_fromNormalization_of_isIntegrallyClosed hU⟩

include m in
/-- A regular point has one preimage in the normalization in its function field. -/
theorem normalization_existsUnique_fibre_regular (x : X)
    [IsRegularLocalRing (X.presheaf.stalk x)] :
    ∃! y, ν (X := X) y = x := by
  obtain ⟨U, _, hxU, hIso⟩ := normalization_isIso_near_regular m x
  let n := ν (X := X)
  let e := @asIso _ _ _ _ (n ∣_ U) hIso
  let u : U.toScheme := ⟨x, hxU⟩
  let y := (n ⁻¹ᵁ U).ι (e.inv u)
  have he : e.hom (e.inv u) = u :=
    congrArg (fun (t : U.toScheme ⟶ U.toScheme) ↦ t u) e.inv_hom_id
  have hy : n y = x := by
    have H := congrArg (fun (g : (n ⁻¹ᵁ U).toScheme ⟶ X) ↦ g (e.inv u))
      (morphismRestrict_ι n U)
    exact H.symm.trans (congrArg U.ι he)
  refine ⟨y, hy, fun z hz ↦ ?_⟩
  obtain ⟨v, hv, hvz⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_morphismRestrict n U) u z hz.symm
  have hv' : v = e.inv u := e.hom.homeomorph.injective (hv.trans he.symm)
  exact hvz.symm.trans (congrArg (n ⁻¹ᵁ U).ι hv')

end RegularPoint

section FiniteCover

variable {K : Type u} [Field K] [PerfectField K] {X S Y : Scheme.{u}} [IsIntegral X]
  [QuasiSeparatedSpace Y] (m : X ⟶ Spec (.of K)) [LocallyOfFiniteType m]
  (f : X ⟶ S) [IsFinite f] (j : S ⟶ Y) [IsOpenImmersion j]

include m in
/-- A unique regular point over an interior point gives a unique point in the proper
normalization over its image. -/
theorem coverNormalization_existsUnique_fibre (y : S) (x : X) (hx : f x = y)
    (hunique : ∀ x' : X, f x' = y → x' = x) [IsRegularLocalRing (X.presheaf.stalk x)] :
    ∃! w, coverNormalizationMap f j w = j y := by
  let n := ν (X := X)
  let e := coverNormalizationInterior f j
  let q := coverNormalizationMap f j
  have H := coverNormalizationInterior_isPullback f j
  obtain ⟨z, hz, hzu⟩ := normalization_existsUnique_fibre_regular m x
  have hcomp : q (e z) = j y := by
    have hw := congrArg (fun (g : (X.fromSpecStalk (genericPoint X)).normalization ⟶ Y) ↦ g z) H.w
    exact hw.trans (congrArg j (congrArg f hz |>.trans hx))
  refine ⟨e z, hcomp, fun w hw ↦ ?_⟩
  obtain ⟨z', hz'e, hz'f⟩ := Scheme.exists_preimage_of_isPullback H w y hw
  have hz' : z' = z := hzu _ (hunique (n z') hz'f)
  exact hz'e.symm.trans (congrArg e hz')

#print axioms coverNormalization_existsUnique_fibre

end FiniteCover

end

end IgusaFullLevelUniversal
