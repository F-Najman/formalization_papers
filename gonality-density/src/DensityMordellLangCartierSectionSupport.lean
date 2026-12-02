import DensitySliceCartierCut
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open AlgebraicGeometry TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity
universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The projective hypersurface associated to a nonzero section on an integral
factor is Cartier. Its support contains the full closed vanishing locus. -/
theorem exists_effectiveCartier_containing_sectionZeros {X : Scheme.{u}} [IsIntegral X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ ∧
        (L.obj.nonvanishingLocus s : Set X)ᶜ ⊆ I.support := by
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := L.property
  have : L.obj.IsLocallyFree := inferInstanceAs M.IsLocallyFree
  have : L.obj.IsFiniteType := inferInstanceAs M.IsFiniteType
  let φ₀ := (L.obj.dualHomUnitEquiv).symm (L.obj.unitHomEquivTop.symm s)
  have hφ₀ : φ₀ ≠ 0 := by
    intro h
    apply hs
    have he := (L.obj.dualHomUnitEquiv).apply_symm_apply (L.obj.unitHomEquivTop.symm s)
    have he' := congrArg L.obj.unitHomEquivTop he
    simpa only [φ₀, L.obj.unitHomEquivTop.apply_symm_apply, h,
      Scheme.Modules.dualHomUnitEquiv_zero, Scheme.Modules.unitHomEquivTop_zero] using he'.symm
  let e : (InvertibleSheaf.dual L).obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let φ : (InvertibleSheaf.dual L).obj ⟶ 𝟙_ X.Modules := e.hom ≫ φ₀
  have hφ : φ ≠ 0 := fun h => hφ₀ ((Limits.comp_eq_zero_iff_of_epi e.hom).mp h)
  have := (InvertibleSheaf.dual L).mono_of_ne_zero_to_unit φ hφ
  refine ⟨φ.imageIdealSheaf, (InvertibleSheaf.dual L).isEffectiveCartier_imageIdealSheaf φ,
    ((InvertibleSheaf.dual L).mk_toInvertibleSheaf_imageIdealSheaf φ).trans
      (LineBundleClass.inv_mk L).symm, ?_⟩
  intro x hx
  obtain ⟨V, t, hxV⟩ := exists_mem_trivialization L.obj x
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let U : X.affineOpens := ⟨W, hW⟩
  let i : W ⟶ V := homOfLE hWV
  let c := trivializationCoordinate L.obj t i
  let sW := L.obj.presheaf.map W.leTop.op s
  let r := c sW
  have hxr : x ∉ X.basicOpen r := by
    rw [show X.basicOpen r = L.obj.nonvanishingLocus sW from
      (nonvanishingLocus_eq_basicOpen (M := L.obj) t i _).symm, nonvanishingLocus_map]
    exact fun h => hx h.2
  apply (φ.imageIdealSheaf.mem_support_iff_of_mem (U := U) hxW).mpr
  apply (Scheme.mem_zeroLocus_iff _ _ _).mpr
  intro a ha
  change a ∈ φ.imageIdeal U at ha
  rw [Scheme.Modules.Hom.mem_imageIdeal] at ha
  obtain ⟨q, rfl⟩ := ha
  let D := e.hom.app W q
  let f : Γ(L.obj, W) →ₗ[Γ(X, W)] Γ(X, W) := ((L.obj.ihomObjEquiv (𝟙_ X.Modules) W D).val.app
    (op (Over.mk (𝟙 W)))).hom
  have heval : φ.app W q = f sW := by
    change φ₀.app W D = f sW
    exact local_evaluation_of_global_section L.obj s W D
  have hsc : sW = r • c.symm 1 := by
    apply c.injective
    simp [r, smul_eq_mul]
  have hfac : φ.app W q = r * f (c.symm 1) := by
    rw [heval, hsc]
    exact f.map_smul r (c.symm 1)
  change x ∉ X.basicOpen (φ.app W q)
  rw [hfac, Scheme.basicOpen_mul]
  exact fun h => hxr h.1

end
end GonalityDensity

#print axioms GonalityDensity.exists_effectiveCartier_containing_sectionZeros
