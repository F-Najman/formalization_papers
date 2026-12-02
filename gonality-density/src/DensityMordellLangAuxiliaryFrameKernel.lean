import DensityMordellLangAuxiliaryFrameCharts
import DensityMordellLangExternalSections

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity
universe u v
noncomputable section

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {I : Type v}
  (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj) (p : I → Γ(M.obj, ⊤))

/-- The actual products with the frame, expressed in the external-line
bundle rather than in a chosen tensor presentation of it. -/
def externalAuxiliaryNumeratorTuple : Γ(F.obj, ⊤) →ₗ[k] (I → Γ(E.obj, ⊤)) where
  toFun q i := e.hom.app ⊤ (tmulRight F.obj (p i) q)
  map_add' x y := by
    funext j
    rw [map_add, map_add]
    rfl
  map_smul' c q := by
    funext j
    change e.hom.app ⊤ (tmulRight F.obj (p j) (c • q)) =
      c • e.hom.app ⊤ (tmulRight F.obj (p j) q)
    rw [base_smul_globalSections, base_smul_globalSections, LinearMap.map_smul, Hom.app_smul]

/-- The compatibility equations on external-line numerators. -/
def externalAuxiliaryCompatibility :
    (I → Γ(E.obj, ⊤)) →ₗ[k] (I × I → Γ((F.obj ⊗ M.obj) ⊗ M.obj, ⊤)) where
  toFun r := auxiliarySectionCompatibility F.obj M p (fun i => e.inv.app ⊤ (r i))
  map_add' x y := by
    rw [← map_add]
    congr 1
    funext j
    change e.inv.app ⊤ (x j + y j) = e.inv.app ⊤ (x j) + e.inv.app ⊤ (y j)
    rw [map_add]
  map_smul' c r := by
    funext j
    change (F.obj ⊗ M.obj).tmulRight (p j.2) (e.inv.app ⊤ (c • r j.1)) -
        (F.obj ⊗ M.obj).tmulRight (p j.1) (e.inv.app ⊤ (c • r j.2)) =
      c • ((F.obj ⊗ M.obj).tmulRight (p j.2) (e.inv.app ⊤ (r j.1)) -
        (F.obj ⊗ M.obj).tmulRight (p j.1) (e.inv.app ⊤ (r j.2)))
    simp only [base_smul_globalSections, Hom.app_smul, LinearMap.map_smul, smul_sub]

set_option backward.isDefEq.respectTransparency false in
/-- The compatibility kernel in external tensor coordinates is the actual
section module of the auxiliary line. -/
def externalAuxiliaryCompatibilityKernelEquiv
    (hCover : ⨆ j, M.obj.nonvanishingLocus (p j) = ⊤) :
    Γ(F.obj, ⊤) ≃ₗ[k] (externalAuxiliaryCompatibility (k := k) F M E e p).ker := by
  let T := externalAuxiliaryNumeratorTuple (k := k) F M E e p
  let C := externalAuxiliaryCompatibility (k := k) F M E e p
  have ha (q : Γ(F.obj, ⊤)) :
      (fun i => e.inv.app ⊤ (T q i)) = auxiliarySectionTuple F.obj M p q := by
    funext i
    change e.inv.app ⊤ (e.hom.app ⊤ (tmulRight F.obj (p i) q)) = _
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id]
    rfl
  have hT (q : Γ(F.obj, ⊤)) : T q ∈ C.ker := by
    rw [LinearMap.mem_ker]
    change auxiliarySectionCompatibility F.obj M p (fun i => e.inv.app ⊤ (T q i)) = 0
    rw [ha, ← LinearMap.mem_ker, ← auxiliarySectionTuple_range_eq_ker F.obj M p hCover]
    exact ⟨q, rfl⟩
  apply LinearEquiv.ofBijective (T.codRestrict C.ker hT)
  constructor
  · intro x y he
    apply injective_auxiliarySectionTuple F.obj M p hCover
    rw [← ha, ← ha]
    exact congrArg (fun r : I → Γ(E.obj, ⊤) => fun i => e.inv.app ⊤ (r i))
      (congrArg Subtype.val he)
  · intro x
    have hh := (LinearMap.mem_ker.mp x.property)
    change auxiliarySectionCompatibility F.obj M p (fun i => e.inv.app ⊤ (x.val i)) = 0 at hh
    rw [← LinearMap.mem_ker, ← auxiliarySectionTuple_range_eq_ker F.obj M p hCover] at hh
    obtain ⟨q, hq⟩ := hh
    refine ⟨q, Subtype.ext (funext fun i => ?_)⟩
    apply (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).injective
    exact (congrFun (ha q) i).trans (congrFun hq i)

/-- The dimension of the genuine section space is the rank of the
compatibility kernel in the external-line coordinates. -/
theorem finrank_externalAuxiliaryCompatibilityKernel
    (hCover : ⨆ j, M.obj.nonvanishingLocus (p j) = ⊤) :
    Module.finrank k (externalAuxiliaryCompatibility (k := k) F M E e p).ker =
      lineBundleSectionFinrank k (LineBundleClass.mk F) := by
  rw [← (externalAuxiliaryCompatibilityKernelEquiv (k := k) F M E e p hCover).finrank_eq,
    lineBundleSectionFinrank_mk]
  exact ((cohomologyZeroBaseLinearEquiv k Y F.obj).finrank_eq).symm

end
end GonalityDensity

#print axioms GonalityDensity.externalAuxiliaryCompatibilityKernelEquiv
#print axioms GonalityDensity.finrank_externalAuxiliaryCompatibilityKernel
