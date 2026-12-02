import DensityMordellLangCanonicalRestriction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-! # High-degree homogeneous forms for polynomial projective space -/

open CategoryTheory AlgebraicGeometry MonoidalCategory MvPolynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable (k : Type u) [Field k] (ι : Type u)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "M" => (ι →₀ k)
local notation "PGrad" => MvPolynomial.homogeneousSubmodule ι k
local notation "SGrad" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k M
local notation "P" => Proj PGrad
local notation "S" => Proj SGrad
local notation "e" => Proj.polynomialProjectiveEmbedding k ι
local notation "b" => Finsupp.basisSingleOne (R := k) (ι := ι)

private theorem symmetricPresentation_eq_basisEquiv :
    (MvPolynomial.symmetricPresentation k ι).toRingHom =
      (SymmetricAlgebra.equivMvPolynomial b).toRingHom := by
  let F : SymmetricAlgebra k M →ₐ[k] MvPolynomial ι k :=
    { toRingHom := (MvPolynomial.symmetricPresentation k ι).toRingHom
      commutes' a := MvPolynomial.symmetricPresentation_algebraMap k ι a }
  have hF : F = (SymmetricAlgebra.equivMvPolynomial b).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply (Module.Basis.ext b)
    intro i
    change MvPolynomial.symmetricPresentation k ι
      (SymmetricAlgebra.ι k M (Finsupp.single i 1)) =
        SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι k M (b i))
    exact (MvPolynomial.symmetricPresentation_ι_single k ι i).trans
      (SymmetricAlgebra.equivMvPolynomial_ι_apply b i).symm
  exact congrArg AlgHom.toRingHom hF

set_option backward.isDefEq.respectTransparency false in
/-- The free symmetric-algebra presentation of polynomial projective space is an isomorphism. -/
theorem isIso_polynomialProjectiveEmbedding : IsIso e := by
  let f := MvPolynomial.symmetricPresentation k ι
  let a := SymmetricAlgebra.equivMvPolynomial b
  let g : PGrad →+*ᵍ SGrad :=
    { toRingHom := a.symm.toRingHom
      map_mem := fun {n p} hp ↦ (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff
        k M b n (a.symm p)).mp (by
          change (a (a.symm p)).IsHomogeneous n
          rw [AlgEquiv.apply_symm_apply]
          exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp hp) }
  have h : ∀ x, f x = a x :=
    DFunLike.congr_fun (symmetricPresentation_eq_basisEquiv k ι)
  have hfg : Function.RightInverse g f := fun p ↦ (h (a.symm p)).trans (a.apply_symm_apply p)
  have hgf : Function.LeftInverse g f := fun x ↦
    (congrArg a.symm (h x)).trans (a.symm_apply_apply x)
  exact (Proj.mapIso f g hfg hgf).isIso_hom

private def polynomialTwistingFiniteLocallyFree (n : ℤ) : FiniteLocallyFreeSheaf P :=
  have hx (i : ι) : (X i : MvPolynomial ι k) ∈ PGrad 1 :=
    (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i)
  have hTop := Proj.iSup_basicOpen_eq_top PGrad (X : ι → MvPolynomial ι k)
    (irrelevant_eq_span_X ι k).le
  have := Proj.isInvertible_twistingSheaf_of_iSup_eq_top X hx hTop n
  (InvertibleSheaf.toFiniteLocallyFree P).obj ⟨Proj.twistingSheaf PGrad n, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
private def polynomialTwistingIso (n : ℤ) :
    (pullback e).obj (Proj.twistingSheaf SGrad n) ≅ Proj.twistingSheaf PGrad n :=
  let f := MvPolynomial.symmetricPresentation k ι
  let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f
    (MvPolynomial.symmetricPresentation_surjective k ι)
  have hIso : IsIso (Proj.pullbackTwistingSheafMap f hf n) :=
    Proj.isIso_pullbackTwistingSheafMap f hf (SymmetricAlgebra.ι k M)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M)
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M id (by simp)) n
  @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap f hf n) hIso

set_option backward.isDefEq.respectTransparency false in
/-- Global sections of the nonnegative polynomial twists come from homogeneous polynomials. -/
theorem surjective_toTwistingSheaf_top_polynomial [Nontrivial ι] (d : ℕ) :
    Function.Surjective (Proj.toTwistingSheaf PGrad (rfl : (d : ℤ) = d) ⊤) := by
  have := isIso_polynomialProjectiveEmbedding k ι
  let F := Proj.twistingSheaf SGrad d
  have hU : IsIso ((pullbackPushforwardAdjunction e).unit.app F) :=
    isIso_unit_app_of_ker_ideal_le_annihilator e F fun V ↦ by
      rw [Scheme.Hom.ker_eq_bot_of_isIso]
      exact bot_le
  let H := sectionsFunctor (X := S) (⊤ : (S).Opens)
  let E := polynomialTwistingIso k ι d
  let g := (pullbackPushforwardAdjunction e).unit.app F ≫ (pushforward e).map E.hom
  have : IsIso g := inferInstance
  have hSurj : Function.Surjective (H.map g) :=
    (ConcreteCategory.bijective_of_isIso (H.map g)).surjective
  intro s
  have hs : e ⁻¹ᵁ (⊤ : (S).Opens) = ⊤ := Scheme.Hom.preimage_top e
  let s₀ : Γ(Proj.twistingSheaf PGrad d, e ⁻¹ᵁ (⊤ : (S).Opens)) :=
    (Proj.twistingSheaf PGrad d).presheaf.map (eqToHom hs).op s
  obtain ⟨a, ha⟩ := hSurj s₀
  obtain ⟨f, hf⟩ := (TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top d b).surjective a
  let Fmap := MvPolynomial.symmetricPresentation k ι
  let hmap := HomogeneousIdeal.irrelevant_le_map_of_surjective Fmap
    (MvPolynomial.symmetricPresentation_surjective k ι)
  refine ⟨⟨Fmap f, Graded.map_mem Fmap f.property⟩, ?_⟩
  let s₁ := Proj.toTwistingSheaf PGrad (rfl : (d : ℤ) = d) ⊤
    ⟨Fmap f, Graded.map_mem Fmap f.property⟩
  apply (ConcreteCategory.bijective_of_isIso
    ((Proj.twistingSheaf PGrad d).presheaf.map (eqToHom hs).op)).injective
  have h₀ : H.map g (Proj.toTwistingSheaf SGrad (rfl : (d : ℤ) = d) ⊤ f) = s₀ := by
    exact (congrArg (fun z : H.obj F ↦ H.map g z) hf).trans ha
  have h₁ := Proj.pullbackTwistingSheafMap_app_pullbackSections Fmap hmap (d : ℤ) ⊤
    (Proj.toTwistingSheaf SGrad (rfl : (d : ℤ) = d) ⊤ f)
  rw [Proj.comap_toTwistingSheaf Fmap hmap] at h₁
  have h₂ : (Proj.twistingSheaf PGrad d).presheaf.map (eqToHom hs).op s₁ =
      Proj.toTwistingSheaf PGrad (rfl : (d : ℤ) = d) (e ⁻¹ᵁ (⊤ : (S).Opens))
        ⟨Fmap f, Graded.map_mem Fmap f.property⟩ := Proj.res_toTwistingSheaf _ _ _
  have hs₀ : (Proj.pullbackTwistingSheafMap Fmap hmap (d : ℤ)).app (e ⁻¹ᵁ (⊤ : (S).Opens))
      (Scheme.Hom.pullbackSections e F ⊤ (Proj.toTwistingSheaf SGrad (rfl : (d : ℤ) = d) ⊤ f)) = s₀ := by
    let a₀ := Proj.toTwistingSheaf SGrad (rfl : (d : ℤ) = d) ⊤ f
    have hEq : H.map g a₀ =
        (Proj.pullbackTwistingSheafMap Fmap hmap (d : ℤ)).app (e ⁻¹ᵁ (⊤ : (S).Opens))
          (Scheme.Hom.pullbackSections e F ⊤ a₀) := by
      unfold g
      rw [H.map_comp]
      rfl
    exact hEq.symm.trans h₀
  exact h₂.trans (h₁.symm.trans hs₀)

set_option backward.isDefEq.respectTransparency false in
/-- For a closed subscheme of polynomial projective space, every section of a high twist lifts
through the ordinary pullback of a homogeneous polynomial. -/
theorem exists_surjective_homogeneousPullback_polynomial [Finite ι] [Nontrivial ι]
    (I : (P).IdealSheafData) :
    ∃ m₀ : ℤ, ∀ (m : ℕ), m₀ ≤ (m : ℤ) →
      Function.Surjective
        (I.subschemeι.pullbackSections (Proj.twistingSheaf PGrad m) ⊤ ∘
          (Proj.toTwistingSheaf PGrad (rfl : (m : ℤ) = m) ⊤)) := by
  have hP : IsLocallyNoetherian P :=
    LocallyOfFiniteType.isLocallyNoetherian (e ≫ TauCeti.SymmetricAlgebra.projToSpec k M)
  have hI := isFiniteType_of_idealSheaf I
  obtain ⟨m₀, hM⟩ := Scheme.Hom.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf e I.sheaf
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hz := hM (m : ℤ) hm 1 one_pos
  have hz' : Subsingleton (Cohomology (I.sheaf ⊗ Proj.twistingSheaf PGrad m) 1) :=
    (cohomologyAddEquivOfIso (whiskerLeftIso I.sheaf (polynomialTwistingIso k ι m))
      1).toEquiv.subsingleton_congr.mp hz
  exact (surjective_pullbackSections_of_subsingleton_cohomology_ideal_tensor I
    (polynomialTwistingFiniteLocallyFree k ι m) hz').comp
      (surjective_toTwistingSheaf_top_polynomial k ι m)

#print axioms isIso_polynomialProjectiveEmbedding
#print axioms surjective_toTwistingSheaf_top_polynomial
#print axioms exists_surjective_homogeneousPullback_polynomial

end
end GonalityDensity
