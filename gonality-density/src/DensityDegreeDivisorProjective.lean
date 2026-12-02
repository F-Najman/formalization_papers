import DensityDivisorEvaluationKernel
import DensityDivisorEvaluationDeterminesAffine
import DensityProjectiveGrassmannian

/-! # Projectivity of the degree-divisor scheme of a curve over a field -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Module.Grassmannian
open scoped TensorProduct

namespace GonalityDensity

noncomputable section
universe u
set_option quotPrecheck false

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyIntegral (C ↘ Spec (.of k))]
  (j : C ⟶ projectiveLine k) [IsFinite j] [j.IsOver (Spec (.of k))]
  {H : Over (Spec (.of k))} [IsProper H.hom] {d : ℕ}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy H)

local notation "f" => (C ↘ Spec (CommRingCat.of k))
local notation "p" => pullback.fst H.hom f
local notation "g" => pullback.snd H.hom f
local notation "i" => Scheme.IdealSheafData.subschemeι (universalDegreeDivisorIdeal r)

set_option backward.isDefEq.respectTransparency false in
private theorem divisorEvaluation_test_relativeKernel
    (L : InvertibleSheaf C)
    [IsFinite ((universalDegreeDivisorIdeal r).subschemeι ≫ pullback.fst H.hom f)]
    [Flat ((universalDegreeDivisorIdeal r).subschemeι ≫ pullback.fst H.hom f)]
    [LocallyOfFinitePresentation ((universalDegreeDivisorIdeal r).subschemeι ≫ pullback.fst H.hom f)]
    {T : Scheme.{u}} (a : T ⟶ H.left) (b : T ⟶ Spec (.of k))
    (ha : b = a ≫ H.hom)
    (s : Γ((Scheme.Modules.pullback b).obj (tilde (curveEvaluationSections f L)), ⊤)) :
    let I := universalDegreeDivisorIdeal r
  let α : Over.mk b ⟶ H := Over.homMk a ha.symm
    let J := (r.homEquiv α).val.val
    let V := curveEvaluationSections f L
    let E := divisorEvaluationBundle f H.hom L i
    let π := divisorEvaluation f H.hom L i
    let M := (Scheme.Modules.pullback (pullback.snd b f)).obj L.obj
    (evaluationPullback H.hom V E π a).app ⊤
      (((pullbackCongr ha).hom.app (tilde V)).app ⊤ s) = 0 ↔
      (((pullbackPushforwardAdjunction J.subschemeι).unit.app M).app ⊤)
        ((curveEvaluationSource f b L).app ⊤ s) = 0 := by
  dsimp only
  let I := universalDegreeDivisorIdeal r
  let α : Over.mk b ⟶ H := Over.homMk a ha.symm
  let q := ((Over.pullback f).map α).left
  let J := (r.homEquiv α).val.val
  have hJ : I.comap q = J := by
    have hMap := r.homEquiv_comp α (𝟙 H)
    rw [Category.comp_id] at hMap
    exact congrArg (fun x ↦ x.val.val) hMap.symm
  let δ := Scheme.IdealSheafData.subschemeMap (I.comap q) I q (I.le_map_comap q)
  have hPB := I.isPullback_subschemeMap_comap p (Over.isPullback_pullback_map_left f α)
  have hz : δ ≫ i ≫ g = (I.comap q).subschemeι ≫ pullback.snd b f := by
    rw [← Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι, Category.assoc]
    exact congrArg ((I.comap q).subschemeι ≫ ·) (Over.w ((Over.pullback f).map α))
  have h := divisorEvaluation_test_eq_zero_iff f H.hom L i ha (I.comap q).subschemeι δ hPB hz s
  let z := (I.comap q).subschemeι
  let M := (Scheme.Modules.pullback (pullback.snd b f)).obj L.obj
  let t := (curveEvaluationSource f b L).app ⊤ s
  have hz' : (relativeDivisorRestriction f b L z).app ⊤ t =
      ((pullbackPushforwardAdjunction z).unit.app M).app ⊤ t :=
    (relativeDivisorRestriction_app f b L z ⊤ t).trans
      ((Scheme.Hom.pullbackSectionsLE_self z M ⊤ t).trans
        (Scheme.Hom.pullbackSections_apply z M ⊤ t))
  rw [hz'] at h
  change _ ↔ ((pullbackPushforwardAdjunction J.subschemeι).unit.app M).app ⊤ t = 0
  rw [← hJ]
  exact h

include j r in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The proper degree-divisor scheme is projective. A high twist gives finite-rank
restriction quotients which determine the actual relative divisor on every affine test. -/
theorem isProjectiveOver_degreeDivisor_of_finite_to_projectiveLine :
    letI : H.left.Over (Spec (.of k)) := ⟨H.hom⟩
    H.left.IsProjectiveOver k := by
  let : H.left.Over (Spec (.of k)) := ⟨H.hom⟩
  have hp : IsProper (H.left ↘ Spec (.of k)) := inferInstanceAs (IsProper H.hom)
  let I := universalDegreeDivisorIdeal r
  have hD : I.IsRelativeEffectiveCartier p := (r.homEquiv (𝟙 H)).val.property
  have hfin : IsFinite (i ≫ p) := hD.isFinite
  have hflat : Flat (i ≫ p) := hD.flat
  have hSmooth : Smooth p := SmoothOfRelativeDimension.smooth 1 _
  have hfp : LocallyOfFinitePresentation (i ≫ p) :=
    TauCeti.locallyOfFinitePresentation_subschemeι_comp_of_isEffectiveCartier hD.isEffectiveCartier
  obtain ⟨m, hm, hDet⟩ :=
    ((eventually_epi_universalDegreeDivisor_actualRestriction j r).and
      (eventually_actualRestriction_kernel_determines_affineDegreeDivisorPoint j r)).exists
  let L := (InvertibleSheaf.pullback j).obj (projectiveLineTwist k m)
  let V := curveEvaluationSections f L
  let E := divisorEvaluationBundle f H.hom L i
  let π := divisorEvaluation f H.hom L i
  have hres : Epi (relativeDivisorRestriction f H.hom L i) := by
    unfold relativeDivisorRestriction
    exact epi_comp' hm (IsIso.epi_of_iso _)
  have hEpi : Epi π := epi_divisorEvaluation f H.hom L i
  have hRank : ∀ x, E.rank x = d := fun x ↦
    (divisorEvaluationBundle_rank f H.hom L i x).trans (congrFun (r.homEquiv (𝟙 H)).property x)
  let : (scheme k V d).Over (Spec (.of k)) := ⟨toSpec k V d⟩
  let γ := grassmannianOfEvaluation H.hom V E π hRank
  have hγOver : γ.IsOver (Spec (.of k)) := ⟨grassmannianOfEvaluation_over H.hom V E π hRank⟩
  have hγMono : Mono γ := by
    apply mono_grassmannianOfEvaluation
    intro A a b hab hK
    let B := a ≫ H.hom
    let T := Over.mk B
    let : IsAffine T.left := inferInstanceAs (IsAffine (Spec A))
    let A₁ : T ⟶ H := Over.homMk a rfl
    let A₂ : T ⟶ H := Over.homMk b hab.symm
    have hEqual (s : Γ((Scheme.Modules.pullback B).obj (tilde V), ⊤)) :=
      testedSectionKernel_eq_of_grassmannianEvaluationKernel_heq H.hom V E π hab hK s
    have hComp₁ := divisorEvaluation_test_relativeKernel r L a B rfl
    have hComp₂ := divisorEvaluation_test_relativeKernel r L b B hab
    have hSurj := (ConcreteCategory.bijective_of_isIso ((curveEvaluationSource f B L).app ⊤)).surjective
    have hAB : A₁ = A₂ := hDet A₁ A₂ (by
      ext s
      obtain ⟨v, rfl⟩ := hSurj s
      exact (hComp₁ v).symm.trans (hEqual v |>.trans (hComp₂ v)))
    exact congrArg Over.Hom.left hAB
  have hVF : Module.Finite k V := finite_curveEvaluationSections j L
  exact isProjectiveOver_of_mono_to_sectionGrassmannian k V d γ

#print axioms isProjectiveOver_degreeDivisor_of_finite_to_projectiveLine

end
end GonalityDensity
