import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward

/-! # Rank and base change for finite divisor evaluation bundles -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

section BaseChange

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem bijective_affine_pushforwardBaseChange_app_app
    (H : IsPullback g' f' f g) [IsAffineHom f] (M : X.Modules) [M.IsQuasicoherent]
    {W : S.Opens} (hW : IsAffineOpen W) {W' : S'.Opens} (hW' : IsAffineOpen W')
    (h : W' ≤ g ⁻¹ᵁ W) :
    Function.Bijective (((pushforwardBaseChange H.toCommSq).app M).app W') := by
  let N := (pushforward f).obj M
  let : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
  let : Module Γ(S, W) Γ((Scheme.Modules.pullback g).obj N, W') := Module.compHom _ (algebraMap Γ(S, W) Γ(S', W'))
  have : IsScalarTower Γ(S, W) Γ(S', W') Γ((Scheme.Modules.pullback g).obj N, W') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let α : Γ(N, W) →ₗ[Γ(S, W)] Γ((Scheme.Modules.pullback g).obj N, W') :=
    { toFun := g.pullbackSectionsLE N W W' h
      map_add' := map_add _
      map_smul' := (g.pullbackSectionsLE N W W' h).map_smulₛₗ }
  have hα := g.isBaseChange_pullbackSectionsLE N hW hW' h (fun _ ↦ rfl) α fun _ ↦ rfl
  have hUY := Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w h
  let : Module Γ(S, W) Γ(M, f ⁻¹ᵁ W) := (inferInstance : Module Γ(S, W) Γ(N, W))
  let : Algebra Γ(S, W) Γ(X, f ⁻¹ᵁ W) := (f.appLE W (f ⁻¹ᵁ W) le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(S, W) Γ(X, f ⁻¹ᵁ W) Γ(M, f ⁻¹ᵁ W) := .of_algebraMap_smul fun r m ↦ by
    rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
    rfl
  let : Module Γ(S', W') Γ((Scheme.Modules.pullback g').obj M, f' ⁻¹ᵁ W') :=
    (inferInstance : Module Γ(S', W') Γ((pushforward f').obj ((Scheme.Modules.pullback g').obj M), W'))
  let : Algebra Γ(S', W') Γ(X', f' ⁻¹ᵁ W') := (f'.appLE W' (f' ⁻¹ᵁ W') le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(S', W') Γ(X', f' ⁻¹ᵁ W') Γ((Scheme.Modules.pullback g').obj M, f' ⁻¹ᵁ W') :=
    .of_algebraMap_smul fun r m ↦ by
      rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
      rfl
  let : Module Γ(S, W) Γ((Scheme.Modules.pullback g').obj M, f' ⁻¹ᵁ W') :=
    Module.compHom _ (algebraMap Γ(S, W) Γ(S', W'))
  have : IsScalarTower Γ(S, W) Γ(S', W') Γ((Scheme.Modules.pullback g').obj M, f' ⁻¹ᵁ W') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hβ := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear g' M H hW hW' h
    (UX := f ⁻¹ᵁ W) le_rfl (hW.preimage f) hUY
  let φ : Γ((Scheme.Modules.pullback g).obj N, W') →ₗ[Γ(S', W')]
      Γ((pushforward f').obj ((Scheme.Modules.pullback g').obj M), W') :=
    { toFun := ((pushforwardBaseChange H.toCommSq).app M).app W'
      map_add' := map_add _
      map_smul' := Hom.app_smul _ }
  exact IsBaseChange.bijective_of_comp_eq hα hβ φ fun s ↦
    (pushforwardBaseChange_app_app_pullbackSectionsLE H.toCommSq M W W' h s).trans
      (Scheme.Hom.pullbackSectionsLEBaseLinear_apply g' M _ h _ _ _ s).symm

/-- Pushforward of a quasicoherent module along an affine map commutes with
arbitrary base change. -/
theorem isIso_affine_pushforwardBaseChange_app
    (H : IsPullback g' f' f g) [IsAffineHom f] (M : X.Modules) [M.IsQuasicoherent] :
    IsIso ((pushforwardBaseChange H.toCommSq).app M) :=
  Hom.isIso_of_isBasis _ g.isBasis_range_affineOpens_le_preimage fun i ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_affine_pushforwardBaseChange_app_app H M i.val.2.property i.val.1.property i.property)

end BaseChange

section Rank

open FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
  (L : InvertibleSheaf X)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pushforward of an invertible sheaf along a finite flat morphism has rank equal
to the degree of the morphism at every point. The restriction to each finite fibre is
free of rank one. -/
theorem rank_pushforward_invertible_apply (y : Y) :
    ((FiniteLocallyFreeSheaf.pushforward f).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).rank y =
      f.finrank y := by
  let k : Type u := Y.residueField y
  let a : Spec (.of k) ⟶ Y := Y.fromSpecResidueField y
  let Z := pullback f a
  let g : Z ⟶ X := pullback.fst f a
  let p : Z ⟶ Spec (.of k) := pullback.snd f a
  let : Z.Over (Spec (.of k)) := ⟨p⟩
  have hP : IsFinite (Z ↘ Spec (.of k)) := inferInstanceAs (IsFinite (pullback.snd f a))
  let L' := (InvertibleSheaf.pullback g).obj L
  let O' : InvertibleSheaf Z := ⟨𝟙_ Z.Modules, inferInstance⟩
  let F := (InvertibleSheaf.toFixedRankOne Z).obj L'
  let G := (InvertibleSheaf.toFixedRankOne Z).obj O'
  obtain ⟨eF⟩ := FixedRank.nonempty_iso_free_of_isFinite k F
  obtain ⟨eG⟩ := FixedRank.nonempty_iso_free_of_isFinite k G
  let e : L'.obj ≅ O'.obj :=
    ((FixedRank.toFiniteLocallyFree Z 1) ⋙ (Scheme.Modules.isFiniteLocallyFree Z).ι).mapIso
      (eF ≪≫ eG.symm)
  let E := ((FiniteLocallyFreeSheaf.pushforward f).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L))
  let U := ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)))
  let H := IsPullback.of_hasPullback f a
  have hL := isIso_affine_pushforwardBaseChange_app H L.obj
  have hO := isIso_affine_pushforwardBaseChange_app H (𝟙_ X.Modules)
  let e' : ((FiniteLocallyFreeSheaf.pullback a).obj E).obj ≅
      ((FiniteLocallyFreeSheaf.pullback a).obj U).obj :=
    asIso ((pushforwardBaseChange H.toCommSq).app L.obj) ≪≫
      (Scheme.Modules.pushforward p).mapIso (e ≪≫ (pullbackObjUnitIso g).symm) ≪≫
      (asIso ((pushforwardBaseChange H.toCommSq).app (𝟙_ X.Modules))).symm
  let z : Spec (.of k) := IsLocalRing.closedPoint k
  have hr := congrArg (fun r : LocallyConstant (Spec (.of k)) ℕ ↦ r z)
    (FiniteLocallyFreeSheaf.rank_eq_of_iso
      (E := (FiniteLocallyFreeSheaf.pullback a).obj E)
      (F := (FiniteLocallyFreeSheaf.pullback a).obj U) e')
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply, FiniteLocallyFreeSheaf.rank_pullback_apply] at hr
  change E.rank (Y.fromSpecResidueField y z) = U.rank (Y.fromSpecResidueField y z) at hr
  rw [Y.fromSpecResidueField_apply] at hr
  exact hr.trans (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply f y)

end Rank

#print axioms isIso_affine_pushforwardBaseChange_app
#print axioms rank_pushforward_invertible_apply

end
end GonalityDensity
