import DensityPicardFibreGenusConstancy
import DensityPicardGrauert
import DVRProperGlobalSections
import Mathlib.RingTheory.Flat.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Universal constant functions on the arithmetic curve

The first cohomology of the structure sheaf is flat over a normal
Noetherian domain. Thus every base change has constant functions,
including base changes to nonreduced schemes.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme Scheme.Modules
open NajmanSupersingular.YOneModel
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => X ↘ Spec (CommRingCat.of R)
local notation "L" => InvertibleSheaf.trivial X

private instance (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := X) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
  ⟨pullback.snd f (Spec.algebraMap R p.asIdeal.ResidueField)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
omit [IsIntegrallyClosed R] in
/-- Flatness of the first cohomology of the structure sheaf follows from
constancy of genus and top-degree base change on the two affine charts. -/
theorem flat_cohomology_one_trivial_of_finite_to_projectiveLine
    (π : X ⟶ projectiveLine R) [IsFinite π] [π.IsOver S] :
    Module.Flat R (Cohomology (L).obj 1) := by
  have : Flat f := inferInstance
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have : Module.Finite R (Cohomology (L).obj 1) :=
    finite_cohomology_of_isFinite_to_projectiveLine R π (L).obj 1
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_affine_opens_of_affine_to_projectiveLine π
  apply Module.flat_of_isLocallyConstant_finrank_fiber
  have hgen : IsLocallyConstant (fun p : PrimeSpectrum R ↦ residueFibreGenus f p) :=
    isLocallyConstant_residueFibreGenus_of_finite_to_projectiveLine π
  have hEq : (fun p : PrimeSpectrum R ↦
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology (L).obj 1))) =
      fun p : PrimeSpectrum R ↦ residueFibreGenus f p := by
    funext p
    let Y := projectiveResidueFiber (X := X) p
    let g := projectiveResidueFiberMap (X := X) p
    have hP : IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) f
        (Spec.algebraMap R p.asIdeal.ResidueField) :=
      IsPullback.of_hasPullback f (Spec.algebraMap R p.asIdeal.ResidueField)
    rw [← finrank_cohomology_one_pullback_eq_finrank_fiber (L).obj hU hV (hU.inf hV) hUV p hP,
      residueFibreGenus_spec]
    exact finrank_cohomology_congr p.asIdeal.ResidueField (InvertibleSheaf.pullbackTrivialObjIso g) 1
  exact hEq ▸ hgen

section AffineBaseChange

variable (π : X ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
  {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A))

include π H in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- Every affine test over the original base gives all the regular
functions of the pulled-back curve from its coefficient ring. -/
theorem baseRingToGlobalSections_bijective_after_affine_baseChange :
    Function.Bijective (baseRingToGlobalSections A Y) := by
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have : Flat f := inferInstance
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_affine_opens_of_affine_to_projectiveLine π
  have : Module.Flat R (((sectionsBasePresheafFunctor R).obj (L).obj).obj (op (U ⊓ V))) :=
    flat_sections_of_flat_stalk R (L).obj (hU.inf hV)
      (fun x ↦ invertibleSheaf_flat_baseStalk (R := R) (L) x)
  have : Module.Flat R (Cohomology (L).obj 1) :=
    flat_cohomology_one_trivial_of_finite_to_projectiveLine π
  let e := LinearEquiv.ofBijective (cohomologyBaseChange H (L).obj 0)
    (bijective_cohomologyBaseChange_zero_of_flat_cohomology_one H (L).obj
      hU hV (hU.inf hV) hUV)
  let r : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let t : Algebra A Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra
  let := r
  let := t
  have hR : Function.Bijective (algebraMap R Γ(X, ⊤)) := by
    change Function.Bijective ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom
    rw [X.baseRingToStructurePresheaf_app_top R]
    exact properGlobalSections_bijective_of_geometricallyIntegral_generic R (FractionRing R)
  let er : R ≃ₗ[R] Γ(X, ⊤) := (AlgEquiv.ofBijective (Algebra.ofId R Γ(X, ⊤)) hR).toLinearEquiv
  let ex : Cohomology (L).obj 0 ≃ₗ[R] R :=
    (trivialCohomologyBaseLinearEquiv R X 0).trans
      ((cohomologyZeroBaseLinearEquiv R X (SheafOfModules.unit X.ringCatSheaf)).trans
        ((structureSheafSectionsBaseLinearEquiv R X).trans er.symm))
  let el := cohomologyBaseLinearEquivOfIso A (InvertibleSheaf.pullbackTrivialObjIso g) 0
  let ey : Cohomology ((Scheme.Modules.pullback g).obj (L).obj) 0 ≃ₗ[A] Γ(Y, ⊤) :=
    el.trans ((trivialCohomologyBaseLinearEquiv A Y 0).trans
      ((cohomologyZeroBaseLinearEquiv A Y (SheafOfModules.unit Y.ringCatSheaf)).trans
        (structureSheafSectionsBaseLinearEquiv A Y)))
  let E : Γ(Y, ⊤) ≃ₗ[A] A :=
    ey.symm ≪≫ₗ e.symm ≪≫ₗ ex.baseChange R A _ _ ≪≫ₗ
      (Algebra.TensorProduct.rid R A A).toLinearEquiv
  have : Module.Flat A Γ(Y, ⊤) := Module.Flat.of_linearEquiv E
  have : Module.Finite A Γ(Y, ⊤) := Module.Finite.equiv E.symm
  have hRank : Module.rankAtStalk (R := A) Γ(Y, ⊤) = 1 := by
    rw [Module.rankAtStalk_eq_of_equiv E]
    ext p
    have : Nontrivial A := nontrivial_of_ne 1 0 fun h ↦
      p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h ▸ p.asIdeal.zero_mem))
    exact congrFun Module.rankAtStalk_self p
  have hEq : algebraMap A Γ(Y, ⊤) = baseRingToGlobalSections A Y := by
    exact congrArg CommRingCat.Hom.hom (Y.baseRingToStructurePresheaf_app_top A)
  rw [← hEq]
  exact Module.algebraMap_bijective_of_rankAtStalk hRank

end AffineBaseChange

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- After arbitrary base change of the curve, the direct image of the
structure sheaf agrees with the base's structure sheaf on every open. -/
theorem isIso_app_of_baseChange_of_finite_to_projectiveLine
    (π : X ⟶ projectiveLine R) [IsFinite π] [π.IsOver S]
    {T Y : Scheme.{u}} {b : T ⟶ S} {q : Y ⟶ T} {g : Y ⟶ X}
    (H : IsPullback g q f b) (V : T.Opens) : IsIso (q.app V) := by
  let ι := T.affineOpens
  have hBasis : Opens.IsBasis (Set.range fun i : ι ↦ i.val) := by
    simpa only [Subtype.range_coe] using T.isBasis_affineOpens
  apply q.isIso_app_of_isBasis hBasis (U := V)
  rintro ⟨U, hU⟩
  let A := Γ(T, U)
  let : Algebra R A := b.sectionsAlgebra U
  let a := hU.fromSpec
  let Z := pullback a q
  let j : Z ⟶ Y := pullback.snd a q
  let p : Z ⟶ Spec A := pullback.fst a q
  let : Z.Over (Spec (.of A)) := ⟨p⟩
  have h₁ : IsPullback j p q a := (IsPullback.of_hasPullback a q).flip
  have h₂ := h₁.paste_horiz H
  rw [b.fromSpec_toSpec hU] at h₂
  have h₃ : IsPullback (j ≫ g) (Z ↘ Spec (.of A)) f (Spec.algebraMap R A) := h₂
  have hp : IsIso p.appTop := by
    have hb := baseRingToGlobalSections_bijective_after_affine_baseChange π h₃
    have : IsIso ((Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hb
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of A)).inv p.appTop
  have h₄ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (pullback.snd a q))
  have hj : j.opensRange = q ⁻¹ᵁ U := by
    rw [← hU.opensRange_fromSpec]
    exact (Scheme.preimage_opensRange_of_isPullback h₁.flip).symm
  have ha : ⊤ ≤ a ⁻¹ᵁ U := by
    have hab : a.opensRange = U := hU.opensRange_fromSpec
    exact le_of_eq ((congrArg (fun W : T.Opens ↦ a ⁻¹ᵁ W) hab).symm.trans
      a.preimage_opensRange).symm
  have hj' : ⊤ ≤ j ⁻¹ᵁ q ⁻¹ᵁ U := hj ▸ j.preimage_opensRange.ge
  have hjIso : IsIso (j.appLE (q ⁻¹ᵁ U) ⊤ hj') := by
    have hJ : q ⁻¹ᵁ U = j ''ᵁ ⊤ := hj.symm.trans j.image_top_eq_opensRange.symm
    apply (j.appLE_congr hj' hJ rfl fun φ ↦ IsIso φ).mpr
    rw [← Scheme.Hom.appIso_hom']
    infer_instance
  have hp' : IsIso (p.appLE ⊤ ⊤ (p.preimage_top).ge) :=
    (Scheme.Hom.appLE_congr _ le_rfl rfl p.preimage_top fun φ ↦ IsIso φ).mp
      (by rw [Scheme.Hom.appLE_eq_app]; exact hp)
  have hEq : q.app U ≫ j.appLE (q ⁻¹ᵁ U) ⊤ hj' =
      a.appLE U ⊤ ha ≫ p.appLE ⊤ ⊤ (p.preimage_top).ge := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.congr_appLE _ h₁.w _ _ _ _
  have haIso : IsIso (a.appLE U ⊤ ha) := by
    rw [hU.fromSpec_appLE_self ha]
    infer_instance
  have : IsIso (q.app U ≫ j.appLE (q ⁻¹ᵁ U) ⊤ hj') := hEq ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (j.appLE (q ⁻¹ᵁ U) ⊤ hj')

#print axioms flat_cohomology_one_trivial_of_finite_to_projectiveLine
#print axioms baseRingToGlobalSections_bijective_after_affine_baseChange
#print axioms isIso_app_of_baseChange_of_finite_to_projectiveLine

end
end GonalityDensity
