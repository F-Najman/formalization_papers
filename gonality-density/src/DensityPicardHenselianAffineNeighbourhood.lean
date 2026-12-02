import DensityPicardFieldAffineNeighbourhood
import DensityPicardFiniteFieldOfDefinition
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Quasi-affine neighbourhoods on a Henselian abelian scheme

Finite point sets specialize to the closed fibre. A single geometric
translate moves their lifts into an affine open. The translating point
lifts through a finite étale local base change, which then gives a
common quasi-affine open on the original model.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

section Translate

variable {S T : Scheme.{u}} (A : AbelianScheme S) (v : T ⟶ S)

local notation "f" => Over.hom A.toOver
local notation "G" => Functor.obj (Over.pullback v) A.toOver

local instance : GrpObj (G) := (A.baseChange v).grpObj

private def sectionOfBaseChange (a : T ⟶ A.toScheme) (ha : a ≫ f = v) : 𝟙_ (Over T) ⟶ G :=
  Over.homMk (pullback.lift a (𝟙 T) (by simpa using ha)) (by
    rw [Over.tensorUnit_hom]
    exact pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
private theorem sectionOfBaseChange_fst (a : T ⟶ A.toScheme) (ha : a ≫ f = v) :
    (sectionOfBaseChange A v a ha).left ≫ pullback.fst f v = a := pullback.lift_fst _ _ _

private theorem sectionProjection_comp (z : 𝟙_ (Over T) ⟶ G) :
    (z.left ≫ pullback.fst f v) ≫ f = v := by
  have hz : z.left ≫ pullback.snd f v = 𝟙 T := (Over.w z).trans Over.tensorUnit_hom
  calc
    (z.left ≫ pullback.fst f v) ≫ f = z.left ≫ pullback.fst f v ≫ f := Category.assoc _ _ _
    _ = z.left ≫ pullback.snd f v ≫ v := by rw [pullback.condition]
    _ = (𝟙 T) ≫ v := by rw [← Category.assoc, hz]
    _ = v := Category.id_comp v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem sectionOfBaseChange_eq (z : 𝟙_ (Over T) ⟶ G) :
    sectionOfBaseChange A v _ (sectionProjection_comp A v z) = z := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact sectionOfBaseChange_fst _ _ _ _
  · change (pullback.lift _ _ _) ≫ pullback.snd _ _ = z.left ≫ (G).hom
    rw [pullback.lift_snd, Over.w z, Over.tensorUnit_hom]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
private theorem leftTranslation_baseChange_proj (a : T ⟶ A.toScheme) (ha : a ≫ f = v)
    {Z : Scheme.{u}} (z : Z ⟶ (G).left) :
    (z ≫ (leftTranslation (sectionOfBaseChange A v a ha)).hom.left) ≫ pullback.fst f v =
      pullback.lift (z ≫ (G).hom ≫ a) (z ≫ pullback.fst f v)
        (by
          change z ≫ pullback.snd f v ≫ a ≫ f = (z ≫ pullback.fst f v) ≫ f
          rw [ha, Category.assoc, ← pullback.condition]) ≫
          μ[A.toOver].left := by
  let E := Over.mk (z ≫ (G).hom)
  let b : E ⟶ G := Over.homMk z rfl
  let s := sectionOfBaseChange A v a ha
  have hu : (toUnit E).left = z ≫ (G).hom := by
    have he : (toUnit E).left ≫ 𝟙 T = E.hom := Over.w (toUnit E)
    exact (Category.comp_id _).symm.trans he
  have h := GroupScheme.pullback_mapGrp_mul_left_fst v (Grp.mk A.toOver) E (toUnit E ≫ s) b
  rw [← comp_leftTranslation_hom b s, Over.comp_left] at h
  refine h.trans ?_
  congr 1
  apply pullback.hom_ext
  · rw [pullback.lift_fst, pullback.lift_fst, Over.comp_left, Category.assoc, sectionOfBaseChange_fst, hu,
      Category.assoc]
  · rw [pullback.lift_snd, pullback.lift_snd]
    rfl

end Translate

section Henselian

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
  [PerfectField (ResidueField R)]

local notation "S" => Spec (CommRingCat.of R)
local notation "c" => CommRingCat.localClosedPoint (CommRingCat.of R)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
omit [IsNoetherianRing R] [PerfectField (ResidueField R)] in
private theorem exists_closed_specialization_in_specialFibre {X : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] (x : X) :
    ∃ y : ↥(pullback c f : Scheme.{u}), IsClosed {y} ∧ x ⤳ pullback.snd c f y := by
  let Y := pullback c f
  let p := pullback.snd c f
  let q := pullback.fst c f
  let x₀ := IsLocalRing.closedPoint R
  have hC : IsClosed (f '' closure ({x} : Set X)) := f.isClosedMap _ isClosed_closure
  obtain ⟨x', hx', hfx'⟩ := (IsLocalRing.specializes_closedPoint (f x)).mem_closed hC
    ⟨x, subset_closure (Set.mem_singleton _), rfl⟩
  have hc : c (default : Spec (.of (ResidueField R))) = f x' := by
    rw [CommRingCat.localClosedPoint_apply, hfx']
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback
    (default : Spec (.of (ResidueField R))) x' hc
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (pullback.fst c f))
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨y, hy, hy'⟩ := nonempty_inter_closedPoints
    (Z := closure ({z} : Set Y)) ⟨z, subset_closure (Set.mem_singleton _)⟩ isClosed_closure.isLocallyClosed
  have hzy : z ⤳ y := specializes_iff_mem_closure.mpr hy
  have hxy : x ⤳ p z := hz.symm ▸ specializes_iff_mem_closure.mpr hx'
  exact ⟨y, mem_closedPoints_iff.mp hy', hxy.trans (hzy.map p.continuous)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Any finite set of points on an abelian scheme over a Noetherian
Henselian local ring with perfect residue field has a common
quasi-affine open neighbourhood. -/
theorem exists_quasiAffineOpen_containing_finite_points_on_abelianScheme_over_henselian
    (A : AbelianScheme S) (E : Set A.toScheme) (hE : E.Finite) :
    ∃ U : A.toScheme.Opens, U.toScheme.IsQuasiAffine ∧ E ⊆ (U : Set A.toScheme) := by
  classical
  let X := A.toScheme
  let f := A.toOver.hom
  let κ := ResidueField R
  let Ω := AlgebraicClosure κ
  let w := Spec.algebraMap κ Ω
  let v := w ≫ c
  let X₀ := pullback c f
  let p₀ := pullback.snd c f
  let q₀ := pullback.fst c f
  have hclosed (x : E) : ∃ y : X₀, IsClosed {y} ∧ x.val ⤳ p₀ y :=
    exists_closed_specialization_in_specialFibre f x.val
  choose y hy hyx using hclosed
  let U₁ : Set X₀ := Set.range y
  let F : Set X := p₀ '' U₁
  have : Finite E := hE.to_subtype
  have hU₁ : U₁.Finite := Set.finite_range _
  let Y := A.baseChange v
  let ρ := pullback.fst f v
  let ψ := pullbackSymmetry f v ≪≫ (pullbackRightPullbackFstIso c f w).symm
  let ρ₀ := ψ.hom ≫ pullback.snd w q₀
  have hρ : ρ₀ ≫ p₀ = ρ := by simp [ρ₀, ψ, ρ, p₀, q₀, v]
  have hF : (ρ ⁻¹' F).Finite := by
    have : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _
      IsLocalRing.residue_surjective
    have : IsClosedImmersion p₀ :=
      inferInstanceAs (IsClosedImmersion (pullback.snd c f))
    have hp₀ : Function.Injective p₀ := p₀.isEmbedding.injective
    have hset : ρ ⁻¹' F = ρ₀ ⁻¹' U₁ := by
      rw [← hρ]
      change (p₀ ∘ ρ₀) ⁻¹' (p₀ '' U₁) = _
      rw [Set.preimage_comp, Set.preimage_image_eq _ hp₀]
    have hf0 : (pullback.snd w q₀ ⁻¹' U₁).Finite := hU₁.preimage' fun pt hpt ↦ by
      obtain ⟨a, rfl⟩ := hpt
      exact finite_preimage_closed_point_of_fieldExtension q₀ (y a) (hy a)
    rw [hset]
    have hψ : Function.Injective ψ.hom := (Scheme.homeoOfIso ψ).injective
    change (ψ.hom ⁻¹' (pullback.snd w q₀ ⁻¹' U₁)).Finite
    exact hf0.preimage hψ.injOn
  let x₀ := A.zeroSection (IsLocalRing.closedPoint R)
  obtain ⟨U, hU, hx₀, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x₀)
  let q : Y.toScheme ⟶ Spec (.of Ω) := Y.toOver.hom
  let zSect : Spec (.of Ω) ⟶ Y.toScheme :=
    pullback.lift (v ≫ A.zeroSection) (𝟙 _) (by simp [A.zeroSection_comp_toOver_hom])
  let z₀ := zSect (default : Spec (.of Ω))
  have hz₀ : ρ z₀ = x₀ := by
    change (zSect ≫ ρ) (default : Spec (.of Ω)) = _
    rw [show zSect ≫ ρ = v ≫ A.zeroSection from pullback.lift_fst _ _ _, Scheme.Hom.comp_apply]
    have hv : v (default : Spec (.of Ω)) = IsLocalRing.closedPoint R := by
      change c (w default) = _
      have he : w (default : Spec (.of Ω)) = (default : Spec (.of κ)) := Subsingleton.elim _ _
      rw [he, CommRingCat.localClosedPoint_apply]
    rw [hv]
  have : Finite (ρ ⁻¹' F) := hF.to_subtype
  obtain ⟨z, hz⟩ := exists_translation_into_open_on_geometric_group
    (fun (a : ρ ⁻¹' F) ↦ a.val) (ρ ⁻¹ᵁ U) ⟨z₀, by change ρ z₀ ∈ U; rwa [hz₀]⟩
  let t := z.left ≫ ρ
  have ht : t ≫ f = v := sectionProjection_comp A v z
  obtain ⟨B, _, _, hEt, hFin, _, j, a, ha, hRed⟩ :=
    exists_finiteEtale_lift_of_smooth_geometricSpecialPoint R Ω f t ht
  let b := Spec.algebraMap R B
  let cB := Spec.map (CommRingCat.ofHom j) ≫ CommRingCat.localClosedPoint (.of B)
  have hcBa : cB ≫ a = t :=
    (Category.assoc (Spec.map (CommRingCat.ofHom j)) (CommRingCat.localClosedPoint (.of B)) a).trans hRed
  have hcBb : cB ≫ b = v := by
    have h : a ≫ f = b := ha
    rw [← h, ← Category.assoc, hcBa, ht]
  let Z := A.baseChange b
  let πZ := pullback.fst f b
  let qZ := pullback.snd f b
  let g : Y.toScheme ⟶ Z.toScheme :=
    pullback.lift ρ (q ≫ cB) (by rw [Category.assoc, hcBb]; exact pullback.condition)
  have hg₁ : g ≫ πZ = ρ := pullback.lift_fst _ _ _
  have hg₂ : g ≫ qZ = q ≫ cB := pullback.lift_snd _ _ _
  have hpb : IsPullback g q qZ cB := by
    apply IsPullback.flip
    refine IsPullback.of_bot (v₂₁ := πZ) (v₂₂ := b) (h₃₁ := f) ?_ hg₂.symm
      (IsPullback.of_hasPullback f b).flip
    · rw [hg₁, hcBb]
      exact (IsPullback.of_hasPullback f v).flip
  let tZ := sectionOfBaseChange A b a ha
  let : GrpObj ((Over.pullback b).obj A.toOver) := Z.grpObj
  let mZ := (leftTranslation tZ).hom.left
  let mY := (leftTranslation z).hom.left
  have hm : (g ≫ mZ) ≫ πZ = mY ≫ ρ := by
    have hb₁ := leftTranslation_baseChange_proj A b a ha g
    have hb₂ := leftTranslation_baseChange_proj A v t ht (𝟙 Y.toScheme)
    have hsec : sectionOfBaseChange A v t ht = z := sectionOfBaseChange_eq A v z
    rw [hsec] at hb₂
    refine hb₁.trans (?_ : _ = mY ≫ ρ)
    refine (Eq.trans ?_ hb₂.symm).trans ?_
    · congr 1
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, Category.id_comp, ← Category.assoc]
        change (g ≫ qZ) ≫ a = q ≫ t
        rw [hg₂, Category.assoc, hcBa]
      · rw [pullback.lift_snd, pullback.lift_snd, hg₁, Category.id_comp]
    · change (𝟙 Y.toScheme ≫ mY) ≫ ρ = _
      rw [Category.id_comp]
  have : IsFinite b := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hFin)
  have : Flat b := inferInstanceAs (Flat (Spec.algebraMap R B))
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have hLoc : IsLocalHom (algebraMap R B) := ((local_hom_tfae _).out 1 5).mpr
    (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap R B) (algebraMap_isIntegral_iff.mpr inferInstance) (maximalIdeal B)))
  have : Module.FaithfullyFlat R B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Surjective b := inferInstanceAs (Surjective (Spec.algebraMap R B))
  have hclosedB (v' : Spec (.of B)) (hv' : b v' = IsLocalRing.closedPoint R) :
      v' = IsLocalRing.closedPoint B := by
    apply PrimeSpectrum.ext
    have hmax : (v'.asIdeal.under R).IsMaximal := by
      change ((b v').asIdeal).IsMaximal
      rw [hv']
      change (maximalIdeal R).IsMaximal
      infer_instance
    exact IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_under _ hmax)
  have : IsIso mZ := (Over.forget (Spec (.of B))).map_isIso (leftTranslation tZ).hom
  let V : (pullback f b : Scheme.{u}).Opens := (mZ ≫ πZ) ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage _
  have : IsAffine V.toScheme := hV
  have hvF : πZ ⁻¹' F ⊆ (V : Set ↥(pullback f b : Scheme.{u})) := by
    intro u hu'
    have hclose : b (qZ u) = IsLocalRing.closedPoint R := by
      obtain ⟨y', hy', he⟩ := hu'
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, ← he,
        ← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      rw [show pullback.fst c f y' = (default : Spec (.of κ)) from Subsingleton.elim _ _]
      exact CommRingCat.localClosedPoint_apply (.of R)
    have hxu : cB (default : Spec (.of Ω)) = qZ u := by
      change CommRingCat.localClosedPoint (.of B) (Spec.map (CommRingCat.ofHom j) default) = _
      rw [show Spec.map (CommRingCat.ofHom j) (default : Spec (.of Ω)) =
        (default : Spec (.of (ResidueField B))) from Subsingleton.elim _ _,
        CommRingCat.localClosedPoint_apply, hclosedB _ hclose]
    obtain ⟨v', hvg, _⟩ := Scheme.exists_preimage_of_isPullback hpb u (default : Spec (.of Ω)) hxu.symm
    change πZ u ∈ F at hu'
    have hv₁ : πZ (g v') = ρ v' := congrArg (fun m : Y.toScheme ⟶ X ↦ m v') hg₁
    have hv' : ρ v' ∈ F := ((congrArg πZ hvg).symm.trans hv₁) ▸ hu'
    have hmU : ρ (mY v') ∈ U := hz ⟨v', hv'⟩
    change πZ (mZ u) ∈ U
    have hv₂ : πZ (mZ (g v')) = ρ (mY v') := congrArg (fun m : Y.toScheme ⟶ X ↦ m v') hm
    exact (hv₂.symm.trans (congrArg (fun x : Z.toScheme ↦ πZ (mZ x)) hvg)) ▸ hmU
  have hNoeth {T : Type u} [CommRing T] [IsNoetherianRing T] {Q : Scheme.{u}}
      (u : Q ⟶ Spec (.of T)) [IsProper u] : NoetherianSpace Q := by
    have : IsLocallyNoetherian Q := LocallyOfFiniteType.isLocallyNoetherian u
    have : CompactSpace Q := QuasiCompact.compactSpace_of_compactSpace u
    have : IsNoetherian Q := ⟨⟩
    infer_instance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : NoetherianSpace X := hNoeth f
  have : NoetherianSpace (pullback f b : Scheme.{u}) := hNoeth Z.toOver.hom
  have : V.toScheme.IsQuasiAffine := inferInstance
  obtain ⟨W, hW, hWF⟩ := exists_quasiAffineOpen_containing_of_finiteFlat_baseChange
    (b : Spec (.of B) ⟶ S) (f : X ⟶ S) F V hvF
  exact ⟨W, hW, fun x hx ↦ (hyx ⟨x, hx⟩).mem_open W.isOpen
    (hWF ⟨y ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩)⟩

end Henselian

#print axioms exists_quasiAffineOpen_containing_finite_points_on_abelianScheme_over_henselian

end
end GonalityDensity
