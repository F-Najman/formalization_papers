import DensityPicardNonspecialSections
import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

/-!
# Base change of the direct image on a nonspecial Picard chart

The canonical comparison on zeroth cohomology determines the actual
base-change morphism of the direct image. On affine bases it suffices to
check this sheaf morphism on global sections.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme
open scoped TensorProduct

namespace GonalityDensity

universe u

noncomputable section

private theorem isScalarTower_baseRing_sections_top
    (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] (M : X.Modules) :
    let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) := by
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  exact IsScalarTower.of_algebraMap_smul fun r s ↦
    (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X M r s).symm

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of A))] {g : Y ⟶ X}

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "f" => (X ↘ Spec (CommRingCat.of R))
local notation "f'" => (Y ↘ Spec (CommRingCat.of A))

set_option backward.isDefEq.respectTransparency false in
/-- For a quasi-compact quasi-separated family over an affine base, if the canonical
zeroth-cohomology comparison is bijective along an affine base change, then the
actual direct-image base-change morphism is an isomorphism. -/
theorem isIso_pushforwardBaseChange_of_bijective_cohomology_zero
    (H : IsPullback g f' f b) [QuasiCompact f] [QuasiSeparated f]
    (M : X.Modules) [M.IsQuasicoherent]
    (h : Function.Bijective (cohomologyBaseChange H M 0)) :
    IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app M) := by
  let N := (Scheme.Modules.pushforward f).obj M
  let P := (Scheme.Modules.pullback b).obj N
  let M' := (Scheme.Modules.pullback g).obj M
  let Q := (Scheme.Modules.pushforward f').obj M'
  let ψ : P ⟶ Q := (Scheme.Modules.pushforwardBaseChange H.toCommSq).app M
  have hb : IsPullback b (Spec (.of A) ↘ Spec (.of A)) (Spec (.of R) ↘ Spec (.of R)) b := by
    rw [specOverSpec_over, specOverSpec_over]
    simpa using (IsPullback.of_vert_isIso (⟨by simp⟩ : CommSq b (𝟙 _) (𝟙 _) b))
  have : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward M f
  have : P.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pullback b).obj N).IsQuasicoherent)
  have : QuasiCompact f' := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  have : QuasiSeparated f' := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
  have : Q.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward M' f'
  let : Module R Γ(P, ⊤) := Module.compHom _ (algebraMap R A)
  let : Module R Γ(Q, ⊤) := Module.compHom _ (algebraMap R A)
  let : IsScalarTower R A Γ(P, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : IsScalarTower R A Γ(Q, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra R Γ(Spec (.of R), ⊤) :=
    (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : Algebra A Γ(Spec (.of A), ⊤) :=
    (((Spec (.of A)).baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra
  have : IsScalarTower R Γ(Spec (.of R), ⊤) Γ(N, ⊤) :=
    isScalarTower_baseRing_sections_top R (Spec (.of R)) N
  have : IsScalarTower A Γ(Spec (.of A), ⊤) Γ(P, ⊤) :=
    isScalarTower_baseRing_sections_top A (Spec (.of A)) P
  let : Module A Γ(P, (b) ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens)) := by
    change Module A Γ(P, ⊤)
    infer_instance
  let : Module R Γ(P, (b) ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens)) :=
    Module.compHom _ (algebraMap R A)
  have : IsScalarTower R A Γ(P, (b) ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra A Γ(Spec (.of A), (b) ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens)) :=
    (((Spec (.of A)).baseRingToStructurePresheaf A).app (op ((b) ⁻¹ᵁ ⊤))).hom.toAlgebra
  have : IsScalarTower A Γ(Spec (.of A), (b) ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens))
      Γ(P, (b) ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens)) := by
    change IsScalarTower A Γ(Spec (.of A), ⊤) Γ(P, ⊤)
    assumption
  let α : Γ(N, ⊤) →ₗ[R] Γ(P, ⊤) :=
    (b).pullbackSectionsBaseLinear (R := R) (S := A) N ⊤ hb.toCommSq
  have hα : IsBaseChange A α :=
    (b).isBaseChange_pullbackSections (R := R) (S := A) N ⊤ hb (isAffineOpen_top _)
  let e₀ : Γ(N, ⊤) ≃ₗ[R] Cohomology M 0 :=
    (cohomologyZeroBaseLinearEquiv R (Spec (.of R)) N).symm ≪≫ₗ
      (f).cohomologyZeroPushforwardBaseLinearEquiv (R := R) M
  let e₁ : Cohomology M' 0 ≃ₗ[A] Γ(Q, ⊤) :=
    ((f').cohomologyZeroPushforwardBaseLinearEquiv (R := A) M').symm ≪≫ₗ
      cohomologyZeroBaseLinearEquiv A (Spec (.of A)) Q
  let e : A ⊗[R] Γ(N, ⊤) ≃ₗ[A] Γ(Q, ⊤) :=
    e₀.baseChange R A _ _ ≪≫ₗ LinearEquiv.ofBijective (cohomologyBaseChange H M 0) h ≪≫ₗ e₁
  let β : Γ(N, ⊤) →ₗ[R] Γ(Q, ⊤) :=
    (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R A Γ(N, ⊤) 1)
  have hβ : IsBaseChange A β := IsBaseChange.of_equiv e (fun _ ↦ rfl)
  let ψ₀ : Γ(P, ⊤) →ₗ[A] Γ(Q, ⊤) :=
    { toFun := ψ.app ⊤
      map_add' := map_add _
      map_smul' r s := by
        rw [base_smul_globalSections, base_smul_globalSections]
        exact Hom.app_smul ψ _ _ }
  have hβ_apply (s : Γ(N, ⊤)) : β s = g.pullbackSections M ⊤ s := by
    change e ((1 : A) ⊗ₜ[R] s) = _
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      LinearEquiv.ofBijective_apply, cohomologyBaseChange_tmul, one_smul]
    have h₀ : cohomologyZeroEquiv M (e₀ s) = s := by
      rw [← cohomologyZeroBaseLinearEquiv_apply R X M]
      dsimp only [e₀, LinearEquiv.trans_apply]
      rw [Scheme.Hom.cohomologyZeroPushforwardBaseLinearEquiv_apply, LinearEquiv.apply_symm_apply]
      exact (cohomologyZeroBaseLinearEquiv R (Spec (.of R)) N).apply_symm_apply s
    have h₁ (x : Cohomology M' 0) : e₁ x = cohomologyZeroEquiv M' x := by
      dsimp only [e₁, LinearEquiv.trans_apply]
      rw [Scheme.Hom.cohomologyZeroPushforwardBaseLinearEquiv_symm_apply]
      exact ((cohomologyZeroBaseLinearEquiv A (Spec (.of A)) Q).apply_symm_apply _).trans
        (cohomologyZeroBaseLinearEquiv_apply A Y M' x)
    rw [h₁, g.cohomologyZeroEquiv_cohomologyPullback, h₀]
  have hcomp (s : Γ(N, ⊤)) : ψ₀ (α s) = β s := by
    rw [hβ_apply]
    have hh := Scheme.Modules.pushforwardBaseChange_app_app_pullbackSectionsLE H.toCommSq M
      ⊤ ⊤ (b).preimage_top.ge s
    change ψ.app ⊤ ((b).pullbackSections N ⊤ s) = g.pullbackSections M ⊤ s
    refine (congrArg (ψ.app ⊤) ((b).pullbackSectionsLE_top N s).symm).trans (hh.trans ?_)
    exact g.pullbackSectionsLE_top M s
  exact isIso_of_bijective_sectionsFunctor_map_top ψ
    (IsBaseChange.bijective_of_comp_eq hα hβ ψ₀ hcomp)

/-- For a nonspecial line bundle on a flat projective family covered by two affine opens,
the actual direct image commutes with arbitrary affine base change. The new base ring
can be non-Noetherian, and the base change need not be flat. -/
theorem isIso_nonspecial_pushforwardBaseChange
    [IsNoetherianRing R] [X.IsProjectiveOver R] [Flat f]
    (H : IsPullback g f' f b) {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) (L : InvertibleSheaf X)
    (h₁ : ∀ p : PrimeSpectrum R, Subsingleton (Cohomology
      ((Scheme.Modules.pullback (projectiveResidueFiberMap (X := X) p)).obj L.obj) 1)) :
    IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app L.obj) :=
  isIso_pushforwardBaseChange_of_bijective_cohomology_zero H L.obj
    (bijective_lineBundle_cohomologyBaseChange_zero_of_residueFibers hU hV hInter hUV L h₁ H)

/-- The direct-image base-change morphism carries the new evaluation to the
pullback of the original evaluation. This identity holds for any commuting square. -/
theorem counit_comp_pullback_pushforwardBaseChange
    {X X' S S' : Scheme.{u}} {f₀ : X ⟶ S} {f₁ : X' ⟶ S'}
    {q : S' ⟶ S} {q' : X' ⟶ X}
    (w : CommSq q' f₁ f₀ q) (M : X.Modules) :
    (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pushforwardBaseChange w).app M) ≫
      (pullbackPushforwardAdjunction f₁).counit.app ((Scheme.Modules.pullback q').obj M) =
    (Scheme.Modules.pullbackComp f₁ q).hom.app ((pushforward f₀).obj M) ≫
      (Scheme.Modules.pullbackCongr w.w.symm).hom.app ((pushforward f₀).obj M) ≫
      (Scheme.Modules.pullbackComp q' f₀).inv.app ((pushforward f₀).obj M) ≫
      (Scheme.Modules.pullback q').map ((pullbackPushforwardAdjunction f₀).counit.app M) := by
  let N := (pushforward f₀).obj M
  let ε := (pullbackPushforwardAdjunction f₀).counit.app M
  let β := Scheme.Modules.pushforwardBaseChange w
  let τ := (Scheme.Modules.pullbackComp f₁ q).hom.app N ≫
    (Scheme.Modules.pullbackCongr w.w.symm).hom.app N ≫
    (Scheme.Modules.pullbackComp q' f₀).inv.app N
  let a := pullbackPushforwardAdjunction f₁
  change (Scheme.Modules.pullback f₁).map (β.app M) ≫
    a.counit.app ((Scheme.Modules.pullback q').obj M) = τ ≫ (Scheme.Modules.pullback q').map ε
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp]
  have hleft : a.unit.app ((Scheme.Modules.pullback q).obj N) ≫
      (pushforward f₁).map ((Scheme.Modules.pullback f₁).map (β.app M)) ≫
      (pushforward f₁).map (a.counit.app ((Scheme.Modules.pullback q').obj M)) = β.app M := by
    have hn := a.unit.naturality (β.app M)
    change β.app M ≫ a.unit.app ((pushforward f₁).obj ((Scheme.Modules.pullback q').obj M)) =
      a.unit.app ((Scheme.Modules.pullback q).obj N) ≫
        (pushforward f₁).map ((Scheme.Modules.pullback f₁).map (β.app M)) at hn
    have ht : a.unit.app ((pushforward f₁).obj ((Scheme.Modules.pullback q').obj M)) ≫
        (pushforward f₁).map (a.counit.app ((Scheme.Modules.pullback q').obj M)) = 𝟙 _ :=
      a.right_triangle_components _
    rw [← Category.assoc, ← hn, Category.assoc, ht]
    exact Category.comp_id (β.app M)
  have hright : a.unit.app ((Scheme.Modules.pullback q).obj N) ≫
      (pushforward f₁).map τ ≫ (pushforward f₁).map ((Scheme.Modules.pullback q').map ε)
      = β.app M := by
    have hu : (Scheme.Modules.pullback q).map ((pullbackPushforwardAdjunction f₀).unit.app N) ≫
        β.app ((Scheme.Modules.pullback f₀).obj N) =
        a.unit.app ((Scheme.Modules.pullback q).obj N) ≫ (pushforward f₁).map τ :=
      Scheme.Modules.pullback_map_unit_comp_pushforwardBaseChange_app w N
    have hn : (Scheme.Modules.pullback q).map ((pushforward f₀).map ε) ≫ β.app M =
        β.app ((Scheme.Modules.pullback f₀).obj N) ≫
          (pushforward f₁).map ((Scheme.Modules.pullback q').map ε) := β.naturality ε
    have ht : (pullbackPushforwardAdjunction f₀).unit.app N ≫ (pushforward f₀).map ε = 𝟙 N :=
      (pullbackPushforwardAdjunction f₀).right_triangle_components M
    rw [← Category.assoc, ← hu, Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp,
      ht]
    exact (congrArg (fun t ↦ t ≫ β.app M) ((Scheme.Modules.pullback q).map_id N)).trans
      (Category.id_comp (β.app M))
  exact hleft.trans hright.symm

end

end GonalityDensity

#print axioms GonalityDensity.isIso_pushforwardBaseChange_of_bijective_cohomology_zero
#print axioms GonalityDensity.isIso_nonspecial_pushforwardBaseChange
#print axioms GonalityDensity.counit_comp_pullback_pushforwardBaseChange
