import DensityPicardNonspecialUniversal

/-!
# Nonspecial direct images under arbitrary test-scheme pullback

For a line bundle on a locally Noetherian parameter scheme whose fibres
are nonspecial rank one, the direct image on every pullback is invertible.
The calculation on two affine charts and flat restriction glue this statement
even when the new testing scheme is not locally Noetherian.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]

local notation "f" => (C ↘ Spec (CommRingCat.of R))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- If the actual line bundle is fibrewise nonspecial rank one on a locally
Noetherian parameter scheme, the direct image after any base change of that
parameter is invertible. The morphism of the curve to the projective line
may be finite, without a supplied closed immersion into projective space. -/
theorem isInvertible_pushforward_pullback_of_nonspecial_of_finite_to_projectiveLine
    (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
    {X T : Scheme.{u}} [IsLocallyNoetherian T]
    {q : X ⟶ T} {g : X ⟶ C} {v : T ⟶ Spec (.of R)}
    (h : IsPullback g q f v) (L : InvertibleSheaf X)
    (hN : ∀ t : T, IsNonspecialRankOneAt q L.obj t)
    {Y V : Scheme.{u}} {s : Y ⟶ V} {a : Y ⟶ X} {w : V ⟶ T}
    (ha : IsPullback a s q w) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V
      ((pushforward s).obj ((Scheme.Modules.pullback a).obj L.obj)) := by
  classical
  let M := (Scheme.Modules.pullback a).obj L.obj
  let N := (pushforward s).obj M
  have : IsProper q := MorphismProperty.of_isPullback h inferInstance
  have : SmoothOfRelativeDimension 1 q := MorphismProperty.of_isPullback h inferInstance
  have : GeometricallyIntegral q := MorphismProperty.of_isPullback h inferInstance
  have : IsProper s := MorphismProperty.of_isPullback ha inferInstance
  have hAffines (x : V) : ∃ (U : T.Opens) (W : V.Opens),
      IsAffineOpen U ∧ IsAffineOpen W ∧ x ∈ W ∧ W ≤ w ⁻¹ᵁ U := by
    obtain ⟨U, hU, h₀, _⟩ := exists_isAffineOpen_mem_and_subset
      (X := T) (U := ⊤) (x := w x) (Opens.mem_top _)
    obtain ⟨W, hW, hx, hWU⟩ := exists_isAffineOpen_mem_and_subset
      (X := V) (U := w ⁻¹ᵁ U) (x := x) h₀
    exact ⟨U, W, hU, hW, hx, hWU⟩
  choose U W hU hW hpt hWU using hAffines
  let cover := (Scheme.AffineOpenCover.ofIsOpenCover W
    (IsOpenCover.mk (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hpt x⟩)) hW).openCover
  apply (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_forall_restrict cover N).mpr
  intro i
  let A := ↥Γ(T, U i)
  let B := ↥Γ(V, W i)
  have : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian ⟨U i, hU i⟩
  let v₀ : Spec (.of A) ⟶ T := (hU i).fromSpec
  let w₀ : Spec (.of B) ⟶ V := (hW i).fromSpec
  have : IsOpenImmersion w₀ := inferInstanceAs (IsOpenImmersion (hW i).fromSpec)
  have hR : Set.range (w₀ ≫ w) ⊆ Set.range v₀ := by
    rw [show Set.range v₀ = (U i : Set T) from (hU i).range_fromSpec]
    rintro _ ⟨z, rfl⟩
    apply hWU i
    have hr : Set.range w₀ = (W i : Set V) := (hW i).range_fromSpec
    change w₀ z ∈ (W i : Set V)
    exact hr ▸ (Set.mem_range_self z : w₀ z ∈ Set.range w₀)
  let z₀ := IsOpenImmersion.lift v₀ (w₀ ≫ w) hR
  have hz₀ : z₀ ≫ v₀ = w₀ ≫ w := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨α, hα⟩ := Spec.map_surjective (v₀ ≫ v)
  let : Algebra R A := α.hom.toAlgebra
  have hv₀ : v₀ ≫ v = Spec.algebraMap R A := hα.symm
  obtain ⟨β, hβ⟩ := Spec.map_surjective z₀
  let : Algebra A B := β.hom.toAlgebra
  have hAB : z₀ = Spec.algebraMap A B := hβ.symm
  let X₀ := pullback q v₀
  let b₀ : X₀ ⟶ X := pullback.fst q v₀
  let q₀ : X₀ ⟶ Spec (.of A) := pullback.snd q v₀
  let : X₀.Over (Spec (.of A)) := ⟨q₀⟩
  have h₀ : IsPullback b₀ q₀ q v₀ := IsPullback.of_hasPullback q v₀
  have h₀' : IsPullback (b₀ ≫ g) q₀ f (Spec.algebraMap R A) := hv₀ ▸ h₀.paste_horiz h
  have : IsProper (X₀ ↘ Spec (.of A)) := show IsProper q₀ from
    MorphismProperty.of_isPullback h₀ inferInstance
  have : SmoothOfRelativeDimension 1 (X₀ ↘ Spec (.of A)) := show SmoothOfRelativeDimension 1 q₀ from
    MorphismProperty.of_isPullback h₀ inferInstance
  have : GeometricallyIntegral (X₀ ↘ Spec (.of A)) := show GeometricallyIntegral q₀ from
    MorphismProperty.of_isPullback h₀ inferInstance
  have : Smooth (X₀ ↘ Spec (.of A)) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨π₀, hπ₀, hπ₀S⟩ :=
    exists_finite_to_projectiveLine_of_affine_baseChange (A := A) (Y := X₀) h₀' π
  let L₀ := (InvertibleSheaf.pullback b₀).obj L
  have hN₀ (p : PrimeSpectrum A) : IsNonspecialRankOneOnField p.asIdeal.ResidueField
      ((Scheme.Modules.pullback (projectiveResidueFiberMap (X := X₀) p)).obj L₀.obj) :=
    (isNonspecialRankOneAt_spec_iff (R := A) (C := X₀) L₀.obj p).mp
      ((isNonspecialRankOneAt_iff_of_isPullback h₀ L.obj p).mpr (hN (v₀ p)))
  have hi₀ := isInvertible_nonspecial_pushforward_of_finite_to_projectiveLine
    π₀ L₀ (fun p ↦ (hN₀ p).2) (fun p ↦ (hN₀ p).1)
  let Y₀ := pullback s w₀
  let c₀ : Y₀ ⟶ Y := pullback.fst s w₀
  let s₀ : Y₀ ⟶ Spec (.of B) := pullback.snd s w₀
  let : Y₀.Over (Spec (.of B)) := ⟨s₀⟩
  have hc : IsPullback c₀ s₀ s w₀ := IsPullback.of_hasPullback s w₀
  let m : Y₀ ⟶ X₀ := pullback.lift (c₀ ≫ a) (s₀ ≫ z₀) (by
    rw [Category.assoc, ha.w, ← Category.assoc, hc.w, Category.assoc,
      Category.assoc, hz₀])
  have hm₁ : m ≫ b₀ = c₀ ≫ a := pullback.lift_fst _ _ _
  have hm₂ : m ≫ q₀ = s₀ ≫ z₀ := pullback.lift_snd _ _ _
  have hm : IsPullback m s₀ q₀ z₀ := by
    refine IsPullback.of_right (h₁₂ := b₀) ?_ hm₂ h₀
    rw [hm₁, hz₀]
    exact hc.paste_horiz ha
  have hm' : IsPullback m (Y₀ ↘ Spec (.of B)) (X₀ ↘ Spec (.of A))
      (Spec.algebraMap A B) := hAB ▸ hm
  have hi₁ := isIso_nonspecial_pushforwardBaseChange_of_finite_to_projectiveLine
    π₀ L₀ (fun p ↦ (hN₀ p).2) hm'
  have hP₀ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of B))
      ((pushforward s₀).obj ((Scheme.Modules.pullback m).obj L₀.obj)) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).prop_of_iso
      (asIso ((Scheme.Modules.pushforwardBaseChange hm'.toCommSq).app L₀.obj))
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback _ _)
  let e : (Scheme.Modules.pullback m).obj L₀.obj ≅
      (Scheme.Modules.pullback c₀).obj M :=
    (Scheme.Modules.pullbackComp m b₀).app L.obj ≪≫
      (Scheme.Modules.pullbackCongr hm₁).app L.obj ≪≫
      ((Scheme.Modules.pullbackComp c₀ a).app L.obj).symm
  let e' := (pushforward s₀).mapIso e
  have hP₁ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of B))
      ((pushforward s₀).obj ((Scheme.Modules.pullback c₀).obj M)) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).prop_of_iso e' hP₀
  have := Scheme.Modules.isIso_pushforwardBaseChange_app hc M
  let E : (Scheme.Modules.pullback w₀).obj N ≅
      (pushforward s₀).obj ((Scheme.Modules.pullback c₀).obj M) :=
    asIso ((Scheme.Modules.pushforwardBaseChange hc.toCommSq).app M)
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).prop_of_iso
    (E.symm ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback w₀).app N).symm) hP₁

#print axioms isInvertible_pushforward_pullback_of_nonspecial_of_finite_to_projectiveLine

end
end GonalityDensity
