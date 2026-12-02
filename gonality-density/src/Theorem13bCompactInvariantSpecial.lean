import Theorem13bCompactInvariantCharts
import Theorem13bCompactInvariantSmooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-! # Smoothness of the special fibre on the normalization charts -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open IsLocalRing IgusaAuxiliaryModuli

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000

variable {X J : Scheme} [IsAffine X] {H : Type} [Group H] [Finite H]
  (σ : H →* Aut X) {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (ResidueField R)]
local notation "Q" => affineSchemeQuotient σ
local notation "q" => affineSchemeQuotientπ σ

/-- Each coarse normalization chart has smooth special fibre once the fine
relative normalization is a smooth curve over the coefficient DVR. -/
theorem quotientNormalization_chart_special_smooth
    (c : Q ⟶ J) [IsAffineHom c] [IsAffineHom (q ≫ c)] (b : J ⟶ Spec (.of R))
    [SmoothOfRelativeDimension 1 ((q ≫ c).fromNormalization ≫ b)]
    [LocallyOfFiniteType (c.fromNormalization ≫ b)] (U : J.affineOpens) :
    Smooth (pullback.snd
      (c.normalizationOpenCover.f U ≫ c.fromNormalization ≫ b)
      (Spec.algebraMap R (ResidueField R))) := by
  let f := q ≫ c
  let W := c ⁻¹ᵁ U.val
  let V := f ⁻¹ᵁ U.val
  have hV : V.IsInvariant σ := fun g ↦ by
    change (σ g).asIso.hom ⁻¹ᵁ (q ≫ c) ⁻¹ᵁ U.val = _
    rw [← Scheme.Hom.comp_preimage, ← Category.assoc, affineSchemeQuotientπ_invariant]
  let := Scheme.sectionsMulSemiringAction σ hV
  let P := Γ(J,U.val)
  let A := Γ(X,V)
  let C := Γ(Q,W)
  let : Algebra P C := (c.app U.val).hom.toAlgebra
  let : Algebra P A := (f.app U.val).hom.toAlgebra
  let : Algebra R P := b.sectionsAlgebra U.val
  let F := integralClosure P A
  let D := integralClosure P C
  have hh := quotientNormalization_chart_fixed σ c U
  change ∃ (_ : SMulCommClass H P A),
    ∃ e : D ≃+* FixedPoints.subring F H,
      ∀ x : P, ((e (algebraMap P D x) : F) : A) = (f.app U.val).hom x at hh
  obtain ⟨_, e, he⟩ := hh
  let d : R →+* D := (algebraMap P D).comp (algebraMap R P)
  let a : R →+* F := (algebraMap P F).comp (algebraMap R P)
  let : Algebra R D := d.toAlgebra
  let : Algebra R F := a.toAlgebra
  let e' : D →+* F := (FixedPoints.subring F H).subtype.comp e.toRingHom
  let : Algebra D F := e'.toAlgebra
  have heR (r : R) : e' (d r) = a r := by
    apply Subtype.ext
    exact he (algebraMap R P r)
  have : IsScalarTower R D F := .of_algebraMap_eq fun r ↦ (heR r).symm
  have : FaithfulSMul D F :=
    (faithfulSMul_iff_algebraMap_injective D F).mpr (Subtype.val_injective.comp e.injective)
  have : SMulCommClass H D F := ⟨fun g y x ↦ by
    change g • (e' y * x) = e' y * (g • x)
    rw [smul_mul']
    exact congrArg (· * (g • x)) ((e y).property g)⟩
  have : SMulCommClass H R F := ⟨fun g r x ↦ by
    change g • (a r * x) = a r * (g • x)
    rw [← heR, smul_mul']
    exact congrArg (· * (g • x)) ((e (d r)).property g)⟩
  have : Algebra.IsInvariant D F H :=
    ⟨fun x hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  let i := f.normalizationOpenCover.f U
  let j := c.normalizationOpenCover.f U
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (f.normalizationOpenCover.f U))
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (c.normalizationOpenCover.f U))
  have hF : SmoothOfRelativeDimension 1 (Spec.algebraMap R F) := by
    have hs : SmoothOfRelativeDimension (0 + 1) (i ≫ f.fromNormalization ≫ b) := inferInstance
    rw [Nat.zero_add] at hs
    have h := normalizationChart_over f b U
    change i ≫ f.fromNormalization ≫ b = Spec.algebraMap R F at h
    exact h ▸ hs
  have hD : j ≫ c.fromNormalization ≫ b = Spec.algebraMap R D := normalizationChart_over c b U
  have : Algebra.FiniteType R F := by
    have : Smooth (Spec.algebraMap R F) := hF.smooth
    have h : LocallyOfFiniteType (Spec.algebraMap R F) := inferInstance
    exact (RingHom.finiteType_algebraMap).mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h)
  have : Algebra.FiniteType R D := by
    have hf : LocallyOfFiniteType (Spec.algebraMap R D) :=
      hD ▸ (inferInstance : LocallyOfFiniteType (j ≫ c.fromNormalization ≫ b))
    exact (RingHom.finiteType_algebraMap).mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hf)
  change Smooth (pullback.snd (j ≫ c.fromNormalization ≫ b) _)
  rw [hD]
  exact invariant_affine_special_smooth (R := R) (C := D) (A := F) (H := H)

/-- The arithmetic coarse normalization has smooth special fibre whenever the
fine normalization is a smooth relative curve. -/
theorem quotientNormalization_special_smooth
    (c : Q ⟶ J) [IsAffineHom c] [IsAffineHom (q ≫ c)] (b : J ⟶ Spec (.of R))
    [SmoothOfRelativeDimension 1 ((q ≫ c).fromNormalization ≫ b)]
    [LocallyOfFiniteType (c.fromNormalization ≫ b)] :
    Smooth (pullback.snd (c.fromNormalization ≫ b) (Spec.algebraMap R (ResidueField R))) := by
  let f := c.fromNormalization ≫ b
  let t := Spec.algebraMap R (ResidueField R)
  let s := pullback.snd f t
  have : LocallyOfFiniteType s := inferInstanceAs (LocallyOfFiniteType (pullback.snd f t))
  have : LocallyOfFinitePresentation s :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType («f» := s)).mpr inferInstance
  change Smooth s
  apply s.smoothLocus_eq_top_iff.mp
  apply top_unique
  intro x _
  have : IsRegularLocalRing ((pullback f t : Scheme).presheaf.stalk x) := by
    let C := c.normalizationOpenCover
    let y := pullback.fst f t x
    let U := C.idx y
    let j := C.f U
    obtain ⟨z,hz⟩ := C.covers y
    let j₀ : Over.mk (j ≫ f) ⟶ Over.mk f := Over.homMk j rfl
    let i := ((Over.pullback t).map j₀).left
    have pb := Over.isPullback_pullback_map_left t j₀
    have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (C.f U))
    have hi : IsOpenImmersion i := MorphismProperty.of_isPullback pb.flip hj
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback pb x z hz.symm
    have hs : Smooth (pullback.snd (j ≫ f) t) := quotientNormalization_chart_special_smooth σ c b U
    have hreg : IsRegularLocalRing ((pullback (j ≫ f) t : Scheme).presheaf.stalk w) :=
      isRegularLocalRing_stalk_of_smooth (pullback.snd (j ≫ f) t) w
    rw [← hw]
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion i w).mpr hreg
  exact s.mem_smoothLocus_of_isRegularLocalRing_stalk

#print axioms quotientNormalization_chart_special_smooth
#print axioms quotientNormalization_special_smooth
end
end Theorem13
