import DensityPicardTranslatedCharts
import DensityPicardNonspecialFieldDivisor
import DensityPicardEvaluationFppf

/-!
# The nonspecial Abel chart from the actual genus-degree Hilbert scheme

The geometric covering and chart injectivity are reduced to membership in
a supplied Hilbert open and invertible direct images giving canonical
evaluation. The open-lift condition for arbitrary tests is stated explicitly.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules (pushforward finrank_cohomology_congr subsingleton_cohomology_congr)
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [IsSepClosed k] {C : Scheme.{u}}
  [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyIntegral (C ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "c" => C ↘ Spec (CommRingCat.of k)
local notation "Pic" => relativePicardFppfSheaf c
local notation "DD" => Subfunctor.toFunctor (relativeEffectiveCartierDegreeSubfunctor c (C.genus k))

variable {H : Over (Spec (.of k))}
  (r : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of k)) (C.genus k)).toFunctor.RepresentableBy H)
  (W : H.left.Opens)

local notation "H_W" => Over.mk (W.ι ≫ H.hom)

/-- Inclusion of an open of the genus-degree divisor scheme, over the field. -/
def genusDivisorOpenInclusion {S₀ : Scheme.{u}} {H : Over S₀} (W : H.left.Opens) :
    Over.mk (W.ι ≫ H.hom) ⟶ H := Over.homMk W.ι rfl

/-- The actual Abel class on the open of the genus-degree divisor scheme. -/
def genusDivisorOpenClass : (Pic).obj.obj (op H_W) :=
  effectiveDivisorPicardClass c (r.homEquiv (genusDivisorOpenInclusion W))

omit [IsSepClosed k] in
theorem genusDivisorOpenClass_map {T : Over S} (a : T ⟶ H_W) :
    (Pic).obj.map a.op (genusDivisorOpenClass r W) =
      effectiveDivisorPicardClass c (r.homEquiv (a ≫ genusDivisorOpenInclusion W)) := by
  rw [genusDivisorOpenClass, effectiveDivisorPicardClass_map, r.homEquiv_comp]

set_option backward.isDefEq.respectTransparency false in
/-- For the genus-degree Hilbert construction over a separably closed field, it suffices
to supply the intrinsic open-lift condition, canonical evaluation on chart pullbacks,
and membership of nonspecial divisors over fields in the chosen open. -/
theorem hasPicardScheme_of_genusDivisor_open
    (hopen : ∀ (T : Over S) (z : (Pic).obj.obj (op T)), ∃ U : T.left.Opens,
      ∀ {V : Over S} (g : V ⟶ T),
        (∃ h : V ⟶ H_W, (Pic).obj.map h.op (genusDivisorOpenClass r W) =
          (Pic).obj.map g.op z) ↔ Set.range g.left ⊆ (U : Set T.left))
    (hEval : ∀ (T : Over S) (a : T ⟶ H_W),
      let D := r.homEquiv (a ≫ genusDivisorOpenInclusion W)
      let L : InvertibleSheaf (pullback T.hom c) := effectiveDivisorAssociatedLineBundle c D
      ∃ hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.left
          ((pushforward (pullback.fst T.hom c)).obj L.obj),
        D.val.val = abelEvaluationZeroIdeal (pullback.fst T.hom c) L hN)
    (hW : ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K],
      let s := Spec.algebraMap k K
      letI : (pullback s c).Over (Spec (.of K)) := ⟨pullback.fst s c⟩
      ∀ (D : (DD).obj (op (Over.mk s))),
        let L : InvertibleSheaf (pullback s c) := effectiveDivisorAssociatedLineBundle c D
        finrank K (Scheme.Modules.Cohomology L.obj 0) = 1 →
        Subsingleton (Scheme.Modules.Cohomology L.obj 1) →
        Set.range (r.homEquiv.symm D).left ⊆ (W : Set H.left)) :
    HasPicardScheme c := by
  refine hasPicardScheme_of_nonspecial_open_chart (C := C) (genusDivisorOpenClass r W) ?_ hopen ?_
  · intro T a b hab
    change (Pic).obj.map a.op (genusDivisorOpenClass r W) =
      (Pic).obj.map b.op (genusDivisorOpenClass r W) at hab
    rw [genusDivisorOpenClass_map, genusDivisorOpenClass_map,
      effectiveDivisorPicardClass_eq_associatedLineBundle,
      effectiveDivisorPicardClass_eq_associatedLineBundle] at hab
    obtain ⟨hNa, hDa⟩ := hEval T a
    obtain ⟨hNb, hDb⟩ := hEval T b
    have h :=
      abelEvaluationZeroIdeal_eq_of_fppfPicard_class c T _ _ hNa hNb hab
    apply Over.OverMorphism.ext
    apply (cancel_mono W.ι).mp
    change (a ≫ genusDivisorOpenInclusion W).left = (b ≫ genusDivisorOpenInclusion W).left
    apply congrArg Over.Hom.left
    apply r.homEquiv.injective
    apply Subtype.ext
    apply Subtype.ext
    exact hDa.trans (h.trans hDb.symm)
  · intro K _ _ _
    dsimp only
    intro L h₀ h₁
    let s := Spec.algebraMap k K
    let _ : (pullback s c).Over (Spec (.of K)) := ⟨pullback.fst s c⟩
    obtain ⟨D, hD⟩ := exists_genusDegreeDivisor_with_lineBundleClass_eq K L h₀ h₁
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hD
    let a := r.homEquiv.symm D
    have hrange : Set.range a.left ⊆ Set.range W.ι := by
      rw [W.range_ι]
      exact hW K D ((finrank_cohomology_congr K (X := pullback s c) e 0).trans h₀)
        ((subsingleton_cohomology_congr e 1).mpr h₁)
    let b := IsOpenImmersion.lift W.ι a.left hrange
    have hb : b ≫ W.ι = a.left := IsOpenImmersion.lift_fac _ _ _
    let b₀ : Over.mk s ⟶ H_W := Over.homMk b (by
      change b ≫ W.ι ≫ H.hom = s
      rw [← Category.assoc, hb]
      exact Over.w a)
    have hb₀ : b₀ ≫ genusDivisorOpenInclusion W = a := Over.OverMorphism.ext hb
    refine ⟨b₀, ?_⟩
    rw [genusDivisorOpenClass_map, hb₀, Equiv.apply_symm_apply,
      effectiveDivisorPicardClass_eq_associatedLineBundle, hD]

#print axioms hasPicardScheme_of_genusDivisor_open

end

end GonalityDensity
