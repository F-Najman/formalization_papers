import DensityCubeRestrictionCone

/-! # Detection of degree-zero cycles by cohomology morphisms -/

open CategoryTheory Limits

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

/-- If the incoming differential in degree zero vanishes, an injective map on degree-zero
cohomology detects degree-zero kernel vectors that survive under its cochain map. -/
theorem eq_zero_of_degreeZero_cycle_mapping_zero
    {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L)
    (hK : K.d (-1) 0 = 0) [Mono (HomologicalComplex.homologyMap φ 0)]
    (x : K.X 0) (hx : (K.d 0 1).hom x = 0) (hzero : (φ.f 0).hom x = 0) :
    x = 0 := by
  let T := ModuleCat.of R R
  let a : T ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X 0) x)
  have ha : a ≫ K.d 0 1 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
    change (K.d 0 1).hom (r • x) = 0
    rw [LinearMap.map_smul, hx, smul_zero]
  have hab : a ≫ φ.f 0 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
    change (φ.f 0).hom (r • x) = 0
    rw [LinearMap.map_smul, hzero, smul_zero]
  let z : T ⟶ K.cycles 0 := K.liftCycles a 1 (by simp) ha
  have hz : z ≫ K.iCycles 0 = a := K.liftCycles_i a 1 (by simp) ha
  have hc : z ≫ HomologicalComplex.cyclesMap φ 0 = 0 := by
    apply (cancel_mono (L.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc, hz, hab, zero_comp]
  have hp : z ≫ K.homologyπ 0 = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap φ 0)).mp
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc, hc,
      zero_comp, zero_comp]
  have hπ : IsIso (K.homologyπ 0) := K.isIso_homologyπ (-1) 0 (by simp) hK
  have hz₀ : z = 0 := (cancel_mono (K.homologyπ 0)).mp (hp.trans (zero_comp).symm)
  have ha₀ : a = 0 := hz.symm.trans (by rw [hz₀, zero_comp])
  have h := congrArg (fun f : T ⟶ K.X 0 ↦ f.hom (1 : R)) ha₀
  change (1 : R) • x = 0 at h
  simpa using h

#print axioms eq_zero_of_degreeZero_cycle_mapping_zero

end
end GonalityDensity
