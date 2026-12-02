import DensityPicardLocalDivisorModel
import DensityPicardNonspecialNoetherianOpen
import DensityHilbertProjective
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample

/-!
# Local Noetherian models of arbitrary affine line bundles

After a high twist by a fixed ample line bundle, a line bundle on an
arbitrary affine test is locally effective. Its actual divisor pulls back
from its Hilbert scheme over the Noetherian ground ring. Untwisting the
universal divisor gives a Noetherian model of the original line bundle
near the chosen point.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {C : Scheme.{u}} [C.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))]
  (π : C ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => C ↘ Spec (CommRingCat.of R)
include π

set_option backward.isDefEq.respectTransparency false in
omit [C.Over (Spec (.of R))] [IsProper (C ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of R))]
  [GeometricallyIntegral (C ↘ Spec (.of R))] [π.IsOver (Spec (.of R))] in
/-- A finite morphism to the projective line supplies an ample invertible sheaf. -/
theorem exists_isAmple_lineBundle_of_finite_to_projectiveLine :
    ∃ A : InvertibleSheaf C, (LineBundleClass.mk A).IsAmple := by
  let B : InvertibleSheaf (projectiveLine R) := ⟨
    Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 1,
    inferInstance⟩
  have hB : (LineBundleClass.mk B).IsAmple :=
    TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R (Fin 2 → R) Nat.one_pos
  refine ⟨(InvertibleSheaf.pullback π).obj B, ?_⟩
  rw [← LineBundleClass.pullback_mk]
  exact hB.pullback π

set_option backward.isDefEq.respectTransparency false in
/-- The degree-divisor functor of a smooth proper curve finite over
the projective line is represented by a scheme. -/
theorem degreeDivisor_isRepresentable_of_finite_to_projectiveLine (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.IsRepresentable := by
  have hπ : π ≫ (projectiveLine R ↘ Spec (.of R)) = f := comp_over π _
  have hrep (q : C ⟶ S) [IsProper q] [SmoothOfRelativeDimension 1 q]
      [GeometricallyIntegral q] (hq : π ≫ (projectiveLine R ↘ Spec (.of R)) = q) :
      (relativeEffectiveCartierDegreeSubfunctor q d).toFunctor.IsRepresentable := by
    subst q
    exact isRepresentable_relativeEffectiveCartierDegree_of_finite_to_projective π d
  exact hrep f hπ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Near any point of an affine test, an actual line bundle on a smooth
proper family finite over the projective line comes from a locally
Noetherian test by an actual pullback. -/
theorem exists_local_noetherian_model_of_affine_lineBundle
    {T : Over S} [IsAffine T.left] (L : InvertibleSheaf (pullback T.hom f))
    (t : T.left) :
    ∃ (V : Over S) (a : V ⟶ T) (_ : IsOpenImmersion a.left)
      (_ : t ∈ Set.range a.left) (H : Over S) (_ : IsLocallyNoetherian H.left)
      (k : V ⟶ H) (M : InvertibleSheaf (pullback H.hom f)),
      Nonempty (((Scheme.Modules.pullback ((Over.pullback f).map k).left).obj M.obj) ≅
        ((Scheme.Modules.pullback ((Over.pullback f).map a).left).obj L.obj)) := by
  obtain ⟨A, hA⟩ := exists_isAmple_lineBundle_of_finite_to_projectiveLine π
  let g := pullback.snd T.hom f
  have : IsAffineHom T.hom := isAffineHom_of_isAffine _
  have : IsAffineHom g :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom f) (P := @IsAffineHom) ‹_›
  let AT := (InvertibleSheaf.pullback g).obj A
  have hAT : (LineBundleClass.mk AT).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hA.pullback g
  obtain ⟨n, hn⟩ := AT.exists_isGloballyGenerated_tensorProduct_tensorPow hAT L
  let K := TauCeti.tensorPow AT n
  let L' := L.tensorProduct K
  obtain ⟨V, a, ha, hta, d, D, hD⟩ :=
    exists_local_degreeDivisor_of_globallyGenerated f L' (hn n le_rfl) t
  obtain ⟨H, ⟨r⟩⟩ := degreeDivisor_isRepresentable_of_finite_to_projectiveLine π d
  let k := r.homEquiv.symm D
  have hproper : IsProper H.hom := isProper_singleDegreeDivisorRepresentative f d r
  have hnoeth : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  let K_H := TauCeti.tensorPow ((InvertibleSheaf.pullback (pullback.snd H.hom f)).obj A) n
  let D_H := effectiveDivisorAssociatedLineBundle f (r.homEquiv (𝟙 H))
  let M := D_H.tensorProduct K_H.dual
  let a' := ((Over.pullback f).map a).left
  let k' := ((Over.pullback f).map k).left
  have ha' : a' ≫ g = pullback.snd V.hom f := Over.w ((Over.pullback f).map a)
  have hk' : k' ≫ pullback.snd H.hom f = pullback.snd V.hom f :=
    Over.w ((Over.pullback f).map k)
  have hK : LineBundleClass.pullback k' (LineBundleClass.mk K_H) =
      LineBundleClass.pullback a' (LineBundleClass.mk K) := by
    have hK_H : LineBundleClass.mk K_H =
        (LineBundleClass.pullback (pullback.snd H.hom f) (LineBundleClass.mk A)) ^ n := by
      change LineBundleClass.mk (TauCeti.tensorPow
        ((InvertibleSheaf.pullback (pullback.snd H.hom f)).obj A) n) = _
      rw [LineBundleClass.mk_tensorPow, LineBundleClass.pullback_mk]
    have hK_T : LineBundleClass.mk K =
        (LineBundleClass.pullback g (LineBundleClass.mk A)) ^ n := by
      change LineBundleClass.mk (TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj A) n) = _
      rw [LineBundleClass.mk_tensorPow, LineBundleClass.pullback_mk]
    rw [hK_H, hK_T, LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, ha', hk']
  have hD_H : LineBundleClass.pullback k' (LineBundleClass.mk D_H) =
      LineBundleClass.pullback a' (LineBundleClass.mk L') := by
    have h := effectiveDivisorAssociatedLineBundle_class_pullback f k (r.homEquiv (𝟙 H))
    rw [← r.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply] at h
    exact h.trans hD
  have hM : LineBundleClass.pullback k' (LineBundleClass.mk M) =
      LineBundleClass.pullback a' (LineBundleClass.mk L) := by
    change LineBundleClass.pullback k' (LineBundleClass.mk (D_H.tensorProduct K_H.dual)) = _
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_inv, hD_H, hK]
    change LineBundleClass.pullback a' (LineBundleClass.mk (L.tensorProduct K)) *
      (LineBundleClass.pullback a' (LineBundleClass.mk K))⁻¹ = _
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul, mul_inv_cancel_right]
  refine ⟨V, a, ha, hta, H, hnoeth, k, M, ?_⟩
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk] at hM
  exact LineBundleClass.mk_eq_mk_iff.mp hM

#print axioms degreeDivisor_isRepresentable_of_finite_to_projectiveLine
#print axioms exists_local_noetherian_model_of_affine_lineBundle

end
end GonalityDensity
