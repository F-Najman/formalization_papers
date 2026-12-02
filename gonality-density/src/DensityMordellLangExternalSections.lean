import DensityMordellLangCartierSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.AffinePushforward
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor

/-!
# Sections of an external tensor product

Flat base change over the field and the projection formula compute
the direct image as a finite biproduct. Thus the global section
dimensions multiply on an actual product.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable (k : Type u) [Field k]

local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
private def specSectionCohomologyEquiv (M : (B).Modules) :
    (moduleSpecΓFunctor (R := CommRingCat.of k)).obj M ≃ₗ[k] Cohomology M 0 := by
  let e : (moduleSpecΓFunctor (R := CommRingCat.of k)).obj M ≃ₗ[k] Γ(M, ⊤) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r m => by
        let m' : Γ(M, ⊤) := m
        change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r) • m' =
          baseRingToGlobalSections k B r • m'
        rw [baseRingToGlobalSections_apply, specOverSpec_over]
        simp }
  exact e.trans (cohomologyZeroBaseLinearEquiv k B M).symm

set_option backward.isDefEq.respectTransparency false in
private def pushforwardProjectiveLineIsoFree {X : Scheme.{u}} [X.Over B] [X.IsProjectiveOver k]
    (M : InvertibleSheaf X) :
    (pushforward (X ↘ B)).obj M.obj ≅ (FiniteLocallyFreeSheaf.free B
      (ULift.{u} (Fin (Module.finrank k (Cohomology M.obj 0))))).obj := by
  let N := (pushforward (X ↘ B)).obj M.obj
  let d := Module.finrank k (Cohomology M.obj 0)
  have hN : N.IsQuasicoherent := inferInstance
  have hE : (moduleSpecΓFunctor (R := CommRingCat.of k)).obj N ≃ₗ[k] Cohomology M.obj 0 :=
    (specSectionCohomologyEquiv k N).trans ((X ↘ B).cohomologyZeroPushforwardBaseLinearEquiv M.obj)
  let hBasis : Cohomology M.obj 0 ≃ₗ[k] (Fin d → k) := (Module.finBasis k _).equivFun
  exact (asIso N.fromTildeΓ).symm ≪≫
    (tilde.functor (CommRingCat.of k)).mapIso (hE.trans hBasis).toModuleIso ≪≫
    FiniteLocallyFreeSheaf.tildePiIsoFree (CommRingCat.of k) d

set_option backward.isDefEq.respectTransparency false in
/-- Multiplicativity of degree-zero cohomology for the external line of
two projective schemes over a field. -/
theorem lineBundleSectionFinrank_external_mul
    {X Y Z : Scheme.{u}} [X.Over B] [Y.Over B] [Z.Over B] [X.IsProjectiveOver k]
    (pX : Z ⟶ X) (pY : Z ⟶ Y) [pX.IsOver B] [pY.IsOver B]
    (h : IsPullback pX pY (X ↘ B) (Y ↘ B))
    (M : InvertibleSheaf X) (L : InvertibleSheaf Y) :
    lineBundleSectionFinrank k (LineBundleClass.pullback pX (LineBundleClass.mk M) *
      LineBundleClass.pullback pY (LineBundleClass.mk L)) =
      lineBundleSectionFinrank k (LineBundleClass.mk M) *
        lineBundleSectionFinrank k (LineBundleClass.mk L) := by
  let E := (InvertibleSheaf.pullback pX).obj M
  let F := (InvertibleSheaf.pullback pY).obj L
  let d := Module.finrank k (Cohomology M.obj 0)
  let I := ULift.{u} (Fin d)
  let N := (pushforward (X ↘ B)).obj M.obj
  let sh := (pushforwardBaseChange h.toCommSq).app M.obj
  have hIso : IsIso sh := isIso_pushforwardBaseChange_app h M.obj
  let e₀ := pushforwardProjectiveLineIsoFree k M
  let e₁ : (pushforward pY).obj E.obj ≅ (FiniteLocallyFreeSheaf.free Y I).obj :=
    (asIso sh).symm ≪≫ (Scheme.Modules.pullback (Y ↘ B)).mapIso e₀ ≪≫
      (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (FiniteLocallyFreeSheaf.pullbackFreeIso (Y ↘ B) I)
  let PF := FiniteLocallyFreeSheaf.pushforwardTensorLeftIso pY
    ((InvertibleSheaf.toFiniteLocallyFree Y).obj L)
  let e₂ : (pushforward pY).obj (E.tensorProduct F).obj ≅ ⨁ fun _ : I => L.obj :=
    (pushforward pY).mapIso (InvertibleSheaf.tensorProductObjIso E F ≪≫ β_ _ _) ≪≫
      (PF.app E.obj).symm ≪≫ (tensorLeft L.obj).mapIso e₁ ≪≫
      (eqToIso (by rw [FiniteLocallyFreeSheaf.free_obj]; rfl)).symm ≪≫
      (SheafOfModules.biproductConstIsoTensorFree L.obj I).symm
  have hComp := ((pY.cohomologyZeroPushforwardBaseLinearEquiv (R := k) _).symm.trans
    (cohomologyBaseLinearEquivOfIso k e₂ 0)).finrank_eq
  rw [finrank_cohomology_biproduct_const] at hComp
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorProduct,
    lineBundleSectionFinrank_mk, lineBundleSectionFinrank_mk, lineBundleSectionFinrank_mk]
  simpa [I, d] using hComp

end
end GonalityDensity

#print axioms GonalityDensity.lineBundleSectionFinrank_external_mul
