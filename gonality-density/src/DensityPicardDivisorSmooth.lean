import DensityPicardDivisorConnected
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Etale.Descent
import Mathlib.AlgebraicGeometry.Morphisms.Descent
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.Flat.Tower

/-!
# Smoothness of the represented relative divisor schemes

The point-addition maps are finite flat and surjective. Smoothness
descends along these maps by flat descent and regularity of the geometric
fibres, using that the structure morphism is already of finite presentation.
-/

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory AlgebraicGeometry
open Opposite TauCeti TauCeti.AlgebraicGeometry TopologicalSpace Scheme
open scoped TensorProduct

namespace GonalityDensity

noncomputable section

universe u

section Algebra

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

set_option backward.isDefEq.respectTransparency false in
private theorem algebraSmooth_of_faithfullyFlat_of_finitePresentation
    [Algebra.FinitePresentation R A] [Module.FaithfullyFlat A B] [Algebra.Smooth R B] :
    Algebra.Smooth R A := by
  have : Module.Flat R B :=
    RingHom.flat_algebraMap_iff.mp (RingHom.smooth_algebraMap.mpr inferInstance).flat
  have : Module.Flat R A := Module.Flat.of_faithfullyFlat_of_flat R A B
  apply Algebra.Smooth.of_formallySmooth_fiber
  intro p _
  let k := p.ResidueField
  let K := AlgebraicClosure k
  have : Algebra.Smooth K (K ⊗[R] B) := inferInstance
  have : IsRegularRing (K ⊗[R] B) := IsRegularRing.of_smooth (R := K)
  have : IsRegularRing (K ⊗[R] A) := TauCeti.IsRegularRing.tensorProduct_of_faithfullyFlat K B
  have : IsRegularRing (K ⊗[k] p.Fiber A) := IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange R k K K A).symm.toRingEquiv
  have : Algebra.Smooth K (K ⊗[k] p.Fiber A) := TauCeti.smooth_of_isRegularRing
  exact (Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K).1

end Algebra

set_option backward.isDefEq.respectTransparency false in
private theorem ringHom_smooth_of_faithfullyFlat_of_finitePresentation
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (φ : R →+* A) (ψ : A →+* B) (hφ : φ.FinitePresentation)
    (hψ : ψ.FaithfullyFlat) (h : (ψ.comp φ).Smooth) : φ.Smooth := by
  let _ : Algebra R A := φ.toAlgebra
  let _ : Algebra A B := ψ.toAlgebra
  let _ : Algebra R B := (ψ.comp φ).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FinitePresentation R A := RingHom.finitePresentation_algebraMap.mp hφ
  have : Module.FaithfullyFlat A B := RingHom.faithfullyFlat_algebraMap_iff.mp hψ
  have : Algebra.Smooth R B := RingHom.smooth_algebraMap.mp h
  exact RingHom.smooth_algebraMap.mpr
    (algebraSmooth_of_faithfullyFlat_of_finitePresentation (B := B))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- Smoothness of a locally finitely presented morphism descends along a
finite flat surjective cover of its source. -/
theorem smooth_of_finite_flat_surjective_cover {X Y S : Scheme.{u}}
    (q : X ⟶ Y) (f : Y ⟶ S) [IsFinite q] [Flat q] [Surjective q]
    [LocallyOfFinitePresentation f] [Smooth (q ≫ f)] : Smooth f := by
  constructor
  intro U hU V hV e
  let W := q ⁻¹ᵁ V
  have hW : IsAffineOpen W := hV.preimage q
  let q' := q.resLE V W le_rfl
  have : IsAffine W.toScheme := hW
  have : IsAffine V.toScheme := hV
  have hq' : Surjective q' := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := q.surjective y.val
    have hxW : x ∈ W := by change q x ∈ V; rw [hx]; exact y.property
    refine ⟨⟨x, hxW⟩, Subtype.ext ?_⟩
    have hpt := congrArg (fun m : W.toScheme ⟶ Y ↦ m ⟨x, hxW⟩)
      (q.resLE_comp_ι (U := V) (V := W) le_rfl)
    exact hpt.trans hx
  have : Flat q' := by dsimp only [q']; infer_instance
  have hFF := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine q').mp
    ⟨inferInstance, hq'⟩
  have hFF' : (q.app V).hom.FaithfullyFlat := by
    have happ : q'.appLE ⊤ ⊤ le_top = q'.appTop := q'.appLE_eq_app
    rw [← happ] at hFF
    dsimp only [q'] at hFF
    rw [Scheme.Hom.resLE_appLE q (show W ≤ q ⁻¹ᵁ V from le_rfl) ⊤ ⊤ (by simp)] at hFF
    rw [q.app_eq_appLE]
    exact (q.appLE_congr (show W ≤ q ⁻¹ᵁ V from le_rfl)
      (by simp) (by simp) (fun φ ↦ φ.hom.FaithfullyFlat)).mpr hFF
  have hcomp := (q ≫ f).smooth_appLE hU hW
    (show W ≤ (q ≫ f) ⁻¹ᵁ U from (Opens.map q.base).monotone e)
  have hcomp' : ((q.app V).hom.comp (f.appLE U V e).hom).Smooth := by
    rw [← CommRingCat.hom_comp, q.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact hcomp
  exact ringHom_smooth_of_faithfullyFlat_of_finitePresentation _ _
    (HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) f inferInstance ⟨U, hU⟩ ⟨V, hV⟩ e)
    hFF' hcomp'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- Every actual relative degree-divisor representative of a smooth proper
curve over a locally Noetherian base is smooth. -/
theorem smooth_degreeDivisorRepresentative {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [IsProper f] [SmoothOfRelativeDimension 1 f]
    (H : ℕ → Over S)
    (r : ∀ d, (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy (H d))
    (d : ℕ) : Smooth (H d).hom := by
  induction d with
  | zero =>
    have hT : IsTerminal (H 0) := IsTerminal.ofUniqueHom (fun _ ↦ (r 0).homEquiv.symm default)
      fun _ _ ↦ (r 0).homEquiv.injective (Subsingleton.elim _ _)
    let e := hT.uniqueUpToIso (Over.mkIdTerminal (X := S))
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso e).hom)
    have he : e.hom.left = (H 0).hom := (Category.comp_id _).symm.trans (Over.w e.hom)
    rw [← he]
    infer_instance
  | succ d ih =>
    let q := (r d).effectiveCartierAddition (r (d + 1))
    let p := fst (H d) (Over.mk f)
    have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
    have : Smooth p.left := inferInstanceAs (Smooth (pullback.fst (H d).hom f))
    have : Smooth (q.left ≫ (H (d + 1)).hom) := by
      rw [Over.w q, ← Over.w p]
      infer_instance
    have : IsProper (H (d + 1)).hom := isProper_degreeDivisorRepresentative f H r (d + 1)
    exact smooth_of_finite_flat_surjective_cover q.left _

set_option backward.isDefEq.respectTransparency false in
/-- If all degrees are represented, any chosen representative of a
single degree is smooth over the base. -/
theorem smooth_singleDegreeDivisorRepresentative {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [IsProper f] [SmoothOfRelativeDimension 1 f]
    (h : ∀ d, (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.IsRepresentable)
    (d : ℕ) {P : Over S}
    (rP : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy P) :
    Smooth P.hom := by
  have hreps (n : ℕ) : ∃ H : Over S,
      Nonempty ((relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy H) := by
    obtain ⟨H, hH⟩ := h n
    exact ⟨H, hH⟩
  choose H hH using hreps
  let r (n : ℕ) := (hH n).some
  have : Smooth (H d).hom := smooth_degreeDivisorRepresentative f H r d
  let e := rP.uniqueUpToIso (r d)
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso e).hom)
  rw [← Over.w e.hom]
  infer_instance

#print axioms smooth_of_finite_flat_surjective_cover
#print axioms smooth_degreeDivisorRepresentative
#print axioms smooth_singleDegreeDivisorRepresentative

end
end GonalityDensity
