import DensityAffineJetIncidence
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-!
# Projective cuts from their actual affine quotient charts
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry MvPolynomial KaehlerDifferential

namespace GonalityDensity

universe u v

noncomputable section

open Scheme

/-- The structure map of the affine quotient chart used by the ideal-sheaf
closed subscheme agrees with its ring-theoretic structure map. -/
theorem ideal_subschemeCover_f_comp_over {k : Type u} [Field k]
    {X : Scheme.{u}} (a : X ⟶ Spec (.of k)) (I : X.IdealSheafData) (U : X.affineOpens) :
    letI : Algebra k Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ a.appLE ⊤ U le_top).hom.toAlgebra
    I.subschemeCover.f U ≫ I.subschemeι ≫ a =
      Spec.map (CommRingCat.ofHom (algebraMap k (Γ(X, U) ⧸ I.ideal U))) := by
  let A := ((Scheme.ΓSpecIso (.of k)).inv ≫ a.appLE ⊤ U le_top).hom
  let : Algebra k Γ(X, U) := A.toAlgebra
  have hA : U.property.fromSpec ≫ a = Spec.map (CommRingCat.ofHom A) := by
    change _ = Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ a.appLE ⊤ U le_top)
    rw [Spec.map_comp]
    have h := IsAffineOpen.SpecMap_appLE_fromSpec a (isAffineOpen_top (Spec (.of k)))
      U.property (show U.val ≤ a ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) from le_top)
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
    exact h.symm
  let q : I.glueDataObj U ⟶ Spec Γ(X, U) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))
  have hι : I.subschemeCover.f U ≫ I.subschemeι = q ≫ U.property.fromSpec :=
    (I.subschemeCover_map_subschemeι U).trans (Category.assoc q U.property.isoSpec.inv U.val.ι)
  refine (Category.assoc (I.subschemeCover.f U) I.subschemeι a).symm.trans ?_
  refine (congrArg (fun j : I.glueDataObj U ⟶ X ↦ j ≫ a) hι).trans ?_
  refine (Category.assoc q U.property.fromSpec a).trans ?_
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫
    (U.property.fromSpec ≫ a) = _
  rw [hA, ← Spec.map_comp]
  rfl

/-- Smoothness of finitely many (or an arbitrary cover of) real affine quotient
charts implies smoothness of the actual closed subscheme. -/
theorem smooth_ideal_subscheme_of_smooth_affine_quotients
    {k : Type u} [Field k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    {ι : Type v} (U : ι → X.affineOpens) (hcover : ∀ x : X, ∃ i, x ∈ (U i).val)
    (h : ∀ i,
      letI : Algebra k Γ(X, U i) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ a.appLE ⊤ (U i) le_top).hom.toAlgebra
      Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(X, U i) ⧸ I.ideal (U i)))) ) ) :
    Smooth (I.subschemeι ≫ a) := by
  have : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  let V : I.subscheme.OpenCover := Scheme.Cover.mkOfCovers ι
    (fun i ↦ I.glueDataObj (U i)) (fun i ↦ I.subschemeCover.f (U i))
    (fun y ↦ by
      obtain ⟨i, hi⟩ := hcover (I.subschemeι y)
      refine ⟨i, ?_⟩
      have hiOpen : IsOpenImmersion (I.subschemeCover.f (U i)) :=
        I.subschemeCover.openCover.map_prop (U i)
      have hmem : y ∈ (I.subschemeCover.f (U i)).opensRange :=
        (I.opensRange_subschemeCover_map (U i)).symm ▸ hi
      exact (Scheme.Hom.mem_opensRange (f := I.subschemeCover.f (U i))).mp hmem)
    (fun i ↦ I.subschemeCover.openCover.map_prop (U i))
  refine IsZariskiLocalAtSource.of_openCover V fun i ↦ ?_
  change Smooth (I.subschemeCover.f (U i) ≫ I.subschemeι ≫ a)
  erw [ideal_subschemeCover_f_comp_over a I (U i)]
  exact h i

/-- A smooth closed cut on a projective scheme is projective over the same
field, with smoothness checked on its actual affine quotient charts. -/
theorem projective_smooth_ideal_subscheme_of_smooth_affine_quotients
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (I : X.IdealSheafData) {ι : Type v} (U : ι → X.affineOpens)
    (hcover : ∀ x : X, ∃ i, x ∈ (U i).val)
    (h : ∀ i,
      letI : Algebra k Γ(X, U i) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ (U i) le_top).hom.toAlgebra
      Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(X, U i) ⧸ I.ideal (U i)))) ) ) :
    letI : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ X ↘ Spec (.of k)⟩
    I.subscheme.IsProjectiveOver k ∧ Smooth (I.subscheme ↘ Spec (.of k)) := by
  let : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ X ↘ Spec (.of k)⟩
  have : I.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  exact ⟨Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι,
    smooth_ideal_subscheme_of_smooth_affine_quotients (X ↘ Spec (.of k)) I U hcover h⟩


section Choose

variable {k : Type u} [Field k] [PerfectField k] [Infinite k]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  {ι : Type v} [Finite ι] (U : ι → X.affineOpens)

local instance (i : ι) : Algebra k Γ(X, U i) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ (U i) le_top).hom.toAlgebra

/-- With the coordinate differential frames on a finite affine cover and
the actual affine equations of the cut, one parameter gives a smooth
projective effective Cartier cut. A further nonzero parameter polynomial can
impose simultaneous open conditions. -/
theorem exists_smooth_projective_cartier_cut_of_affine_jet_equations
    {σ : Type u} (hcover : ∀ y : X, ∃ i, y ∈ (U i).val)
    [∀ i, IsDomain Γ(X, U i)] [∀ i, Algebra.Smooth k Γ(X, U i)]
    (α β : ι → Type u) [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (indices : ∀ i, (α i ⊕ (Unit ⊕ β i)) ≃ σ)
    (b : ∀ i, Module.Basis (β i) Γ(X, U i) Ω[Γ(X, U i)⁄k])
    (x : ∀ i, α i → Γ(X, U i)) (t : ∀ i, β i → Γ(X, U i))
    (hd : ∀ i, ringKrullDim Γ(X, U i) ≤ Nat.card (β i))
    (ht : ∀ i j, D k Γ(X, U i) (t i j) = b i j)
    (I : (σ → k) → X.IdealSheafData)
    (hI : ∀ a i, (I a).ideal (U i) =
      Ideal.span (Set.singleton
        (aeval (R := Γ(X, U i)) (fun j ↦ algebraMap k Γ(X, U i) (a (indices i j)))
          (affineJetValue (x i) (t i)))))
    (Q : MvPolynomial σ k) (hQ : Q ≠ 0) :
    ∃ a : σ → k, eval a Q ≠ 0 ∧ (I a).IsEffectiveCartier ∧
      letI : (I a).subscheme.Over (Spec (.of k)) :=
        ⟨(I a).subschemeι ≫ X ↘ Spec (.of k)⟩
      (I a).subscheme.IsProjectiveOver k ∧ Smooth ((I a).subscheme ↘ Spec (.of k)) := by
  obtain ⟨a, ha, H⟩ :=
    exists_common_smooth_coefficients_for_affine_jet_charts
      (fun i ↦ Γ(X, U i)) α β indices b x t hd ht Q hQ
  refine ⟨a, ha, ?_, ?_⟩
  · apply (IdealSheafData.isEffectiveCartier_iff (I a)).mpr
    intro y
    obtain ⟨i, hy⟩ := hcover y
    let f := aeval (R := Γ(X, U i))
      (fun j ↦ algebraMap k Γ(X, U i) (a (indices i j))) (affineJetValue (x i) (t i))
    exact ⟨U i, hy, f, IsSMulRegular.of_ne_zero (H i).1, hI a i⟩
  · apply projective_smooth_ideal_subscheme_of_smooth_affine_quotients (I a) U hcover
    intro i
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(X, U i) ⧸ (I a).ideal (U i)))))
    rw [hI a i]
    exact (H i).2

end Choose

end

end GonalityDensity

#print axioms GonalityDensity.ideal_subschemeCover_f_comp_over
#print axioms GonalityDensity.smooth_ideal_subscheme_of_smooth_affine_quotients
#print axioms GonalityDensity.projective_smooth_ideal_subscheme_of_smooth_affine_quotients

#print axioms GonalityDensity.exists_smooth_projective_cartier_cut_of_affine_jet_equations
