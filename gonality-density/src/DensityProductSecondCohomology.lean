import SurfaceFrobeniusProjection
import DensityTranslationIntersection
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Curves.HighDegree

/-!
# Second cohomology on a product of projective curves

If the first cohomology on every fibre of one projection vanishes,
the second cohomology on the product vanishes. This uses two affine
opens of the base and the affine cohomology and base-change theorem.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme Scheme.Modules

set_option maxHeartbeats 1000000

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] {C B : Scheme.{u}}
  [C.Over (Spec (.of k))] [B.Over (Spec (.of k))]
  [C.IsProjectiveOver k] [B.IsProjectiveOver k]

local notation "c" => (C ↘ Spec (CommRingCat.of k))
local notation "b" => (B ↘ Spec (CommRingCat.of k))
local notation "X" => (pullback c b : Scheme)
local notation "p" => pullback.fst c b
local notation "q" => pullback.snd c b

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing on the fibres forces second-cohomology vanishing on a product
of projective schemes of dimension at most one. -/
theorem subsingleton_cohomology_two_of_fibrewise_one_product
    (hc : topologicalKrullDim C ≤ 1) (hb : topologicalKrullDim B ≤ 1)
    (M : (X).Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hF : ∀ {F : Type u} [Field F] {Y : Scheme.{u}} (y : Spec (.of F) ⟶ B)
      (j : Y ⟶ X) (y' : Y ⟶ Spec (.of F)), IsPullback j y' q y →
      Subsingleton (Cohomology ((Scheme.Modules.pullback j).obj M) 1)) :
    Subsingleton (Cohomology M 2) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_affine_opens_of_isProjectiveOver (k := k) hb
  have hVac (W : B.Opens) (hW : IsAffineOpen W) :
      Subsingleton (cohomologyOn M 1 (q ⁻¹ᵁ W)) ∧
      Subsingleton (cohomologyOn M 2 (q ⁻¹ᵁ W)) := by
    let R := ↥Γ(B, W)
    let : Algebra k R := (b).sectionsAlgebra W
    have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian b
    have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
    let j₀ : Spec (.of R) ⟶ B := hW.fromSpec
    have : IsOpenImmersion j₀ := inferInstanceAs (IsOpenImmersion hW.fromSpec)
    let Y := pullback q j₀
    let j : Y ⟶ X := pullback.fst q j₀
    let r : Y ⟶ Spec (.of R) := pullback.snd q j₀
    let : Y.Over (Spec (.of R)) := ⟨r⟩
    let hr : IsPullback j r q j₀ := IsPullback.of_hasPullback q j₀
    have : IsOpenImmersion j := MorphismProperty.of_isPullback hr.flip inferInstance
    have hchart : j₀ ≫ b = Spec.algebraMap k R := (b).fromSpec_toSpec hW
    have hpb : IsPullback (j ≫ p) r c (Spec.algebraMap k R) := hchart ▸
      hr.paste_horiz (IsPullback.of_hasPullback c b)
    have : Y.IsProjectiveOver R := isProjectiveOver_of_isPullbackSpecAlgebraMap hpb
    have : IsAffineHom (j ≫ p) := MorphismProperty.of_isPullback hpb.flip inferInstance
    have : IsSeparated (Y ↘ Spec (.of R)) := inferInstance
    have : IsSeparated (terminal.from Y) := by
      rw [← terminal.comp_from r]
      exact inferInstanceAs (IsSeparated ((Y ↘ Spec (.of R)) ≫ terminal.from _))
    obtain ⟨U', V', hU', hV', hcover'⟩ := exists_two_affine_opens_of_isProjectiveOver (k := k) hc
    let P := (j ≫ p) ⁻¹ᵁ U'
    let Q := (j ≫ p) ⁻¹ᵁ V'
    have hP : IsAffineOpen P := hU'.preimage _
    have hQ : IsAffineOpen Q := hV'.preimage _
    have hCov : P ⊔ Q = ⊤ := (j ≫ p).preimage_sup_eq_top hcover'
    let N := (Scheme.Modules.pullback j).obj M
    have h₂ : Subsingleton (Cohomology N 2) :=
      subsingleton_cohomology_of_two_le_of_isAffineOpen N hP hQ (hP.inf hQ) hCov 2 le_rfl
    have h₁ : Subsingleton (Cohomology N 1) := by
      apply (subsingleton_cohomology_one_iff_forall_isMaximal (R := R) N hP hQ
        (hP.inf hQ) hCov).mpr
      intro t _
      let f := Spec.algebraMap R t.asIdeal.ResidueField
      let Z := pullback r f
      let l : Z ⟶ Y := pullback.fst r f
      let s : Z ⟶ Spec (.of t.asIdeal.ResidueField) := pullback.snd r f
      have H : IsPullback (l ≫ j) s q (f ≫ j₀) :=
        (IsPullback.of_hasPullback r f).paste_horiz hr
      have h := hF (f ≫ j₀) (l ≫ j) s H
      exact (subsingleton_cohomology_congr ((Scheme.Modules.pullbackComp l j).app M) 1).mpr h
    have hOpen : j.opensRange = q ⁻¹ᵁ W := by
      change (pullback.fst q j₀).opensRange = _
      rw [Scheme.Hom.opensRange_pullbackFst, show j₀.opensRange = W from hW.opensRange_fromSpec]
    have hRestrict (n : ℕ) (h : Subsingleton (Cohomology N n)) :
        Subsingleton (cohomologyOn M n (q ⁻¹ᵁ W)) := by
      have h' := (subsingleton_cohomology_congr
        ((Scheme.Modules.restrictFunctorIsoPullback j).app M) n).mpr h
      rw [← hOpen]
      exact (Scheme.Modules.cohomologyOnOpensRangeIso j M n).addCommGroupIsoToAddEquiv.injective.subsingleton
    exact ⟨hRestrict 1 h₁, hRestrict 2 h₂⟩
  have : IsSeparated (terminal.from B) := by
    rw [← terminal.comp_from b]
    infer_instance
  apply subsingleton_cohomology_succ M ((q).preimage_sup_eq_top hUV) 1
  · exact (hVac (U ⊓ V) (hU.inf hV)).1
  · exact (hVac U hU).2
  · exact (hVac V hV).2

#print axioms subsingleton_cohomology_two_of_fibrewise_one_product

end
end GonalityDensity

