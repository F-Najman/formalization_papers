import DensityPicardPushforwardBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite

/-!
# Nonspecial cohomology on a finite cover of the projective line

The arithmetic modular family is finite over the projective j-line. Its two
affine charts give the cohomological vanishing and arbitrary affine base change
used for the nonspecial Picard chart, without a chosen embedding of the family
into a projective space.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open Scheme Module

namespace GonalityDensity

noncomputable section

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  [X.Over (Spec (.of R))]

local notation "f" => (X ↘ Spec (CommRingCat.of R))

omit [X.Over (Spec (.of R))] in
/-- An affine map to the projective line has a cover by two affine opens.
The intersection is affine when the structural morphism is separated. -/
theorem exists_two_affine_opens_of_affine_to_projectiveLine
    (π : X ⟶ projectiveLine R) [IsAffineHom π] :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  let U := Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R 0)
  let V := Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R 1)
  refine ⟨π ⁻¹ᵁ U, π ⁻¹ᵁ V, (projectiveLine.isAffineOpen_basicOpen_coord R 0).preimage π,
    (projectiveLine.isAffineOpen_basicOpen_coord R 1).preimage π, ?_⟩
  rw [← Scheme.Hom.preimage_sup, projectiveLine.basicOpen_coord_sup_eq_top,
    Scheme.Hom.preimage_top]

private theorem isProper_of_finite_to_projectiveLine
    (π : X ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))] :
    IsProper f := by
  rw [← comp_over π (Spec (.of R))]
  infer_instance

section Cohomology

variable [IsNoetherianRing R] [Flat (X ↘ Spec (.of R))]
    (π : X ⟶ projectiveLine R) [IsFinite π] [π.IsOver (Spec (.of R))]
    (L : InvertibleSheaf X)

local instance (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := X) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
  ⟨pullback.snd f (Spec.algebraMap R p.asIdeal.ResidueField)⟩

private abbrev finiteCurveResidueLineBundle (L : InvertibleSheaf X) (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := X) p).Modules :=
  (Scheme.Modules.pullback (projectiveResidueFiberMap (X := X) p)).obj L.obj

include π in
/-- The rank-one nonspecial locus is open on a flat curve finite over the projective line. -/
theorem isOpen_nonspecial_rank_one_of_finite_to_projectiveLine :
    IsOpen {p : PrimeSpectrum R |
      finrank p.asIdeal.ResidueField (Cohomology (finiteCurveResidueLineBundle L p) 0) = 1 ∧
      Subsingleton (Cohomology (finiteCurveResidueLineBundle L p) 1)} := by
  have : IsProper f := isProper_of_finite_to_projectiveLine π
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  have (n : ℕ) : Module.Finite R (Cohomology L.obj n) :=
    finite_cohomology_of_isFinite_to_projectiveLine R π L.obj n
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_affine_opens_of_affine_to_projectiveLine π
  have hv (p : PrimeSpectrum R) (n : ℕ) (hn : 2 ≤ n) :
      Subsingleton (Cohomology (finiteCurveResidueLineBundle L p) n) := by
    let b := Spec.algebraMap R p.asIdeal.ResidueField
    let g := projectiveResidueFiberMap (X := X) p
    have : IsAffineHom b := isAffineHom_of_isAffine b
    have : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback f b).flip inferInstance
    have : IsSeparated (projectiveResidueFiber (X := X) p ↘ Spec (.of p.asIdeal.ResidueField)) :=
      inferInstanceAs (IsSeparated (pullback.snd f b))
    apply subsingleton_cohomology_of_two_le_of_isSeparated (R := p.asIdeal.ResidueField)
      ⟨g ⁻¹ᵁ U, g ⁻¹ᵁ V, hU.preimage g, hV.preimage g, ?_⟩ _ n hn
    rw [← Scheme.Hom.preimage_sup, hUV, Scheme.Hom.preimage_top]
  have hχ := isLocallyConstant_eulerCharBelow_fiber (R := R) L.obj
    (fun x ↦ invertibleSheaf_flat_baseStalk L x) (fun _ ↦ inferInstance) 2 hv
  have hχ₁ := (IsLocallyConstant.iff_isOpen_fiber.mp hχ) 1
  have h₁ : IsOpen {p : PrimeSpectrum R |
      Subsingleton (Cohomology (finiteCurveResidueLineBundle L p) 1)} := by
    convert (Module.isClosed_support (R := R) (M := Cohomology L.obj 1)).isOpen_compl using 1
    ext p
    exact subsingleton_cohomology_one_pullback_iff_notMem_support
      L.obj hU hV (hU.inf hV) hUV p (IsPullback.of_hasPullback f
        (Spec.algebraMap R p.asIdeal.ResidueField))
  convert hχ₁.inter h₁ using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  rw [eulerCharBelow_two]
  constructor <;> rintro ⟨hc, hv⟩ <;> refine ⟨?_, hv⟩
  · let _ := hv
    simp [hc, Module.finrank_zero_of_subsingleton]
  · let _ := hv
    simpa [Module.finrank_zero_of_subsingleton] using hc

variable (h₁ : ∀ p : PrimeSpectrum R, Subsingleton (Cohomology
    ((Scheme.Modules.pullback (projectiveResidueFiberMap (X := X) p)).obj L.obj) 1))
  (h₀ : ∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField (Cohomology
    ((Scheme.Modules.pullback (projectiveResidueFiberMap (X := X) p)).obj L.obj) 0) = 1)

include π h₁ h₀ in
/-- The actual direct image of a nonspecial rank-one line bundle on a flat
finite cover of the projective line is invertible. -/
theorem isInvertible_nonspecial_pushforward_of_finite_to_projectiveLine :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of R))
      ((pushforward f).obj L.obj) := by
  have : IsProper f := isProper_of_finite_to_projectiveLine π
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  have (n : ℕ) : Module.Finite R (Cohomology L.obj n) :=
    finite_cohomology_of_isFinite_to_projectiveLine R π L.obj n
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_affine_opens_of_affine_to_projectiveLine π
  have hUV' := hU.inf hV
  have (W : X.Opens) (hW : IsAffineOpen W) :
      Module.Flat R (((sectionsBasePresheafFunctor R).obj L.obj).obj (op W)) :=
    flat_sections_of_flat_stalk R L.obj hW (fun x ↦ invertibleSheaf_flat_baseStalk L x.val)
  have := this U hU
  have := ‹∀ (W : X.Opens), IsAffineOpen W → Module.Flat R _› V hV
  have := ‹∀ (W : X.Opens), IsAffineOpen W → Module.Flat R _› (U ⊓ V) hUV'
  have hs : Subsingleton (Cohomology L.obj 1) :=
    (subsingleton_cohomology_one_iff_forall_isMaximal L.obj hU hV hUV' hUV).mpr
      (fun r _ ↦ h₁ r)
  have : Module.Flat R (Cohomology L.obj 0) :=
    flat_cohomology_zero_of_forall_isMaximal L.obj hU hV hUV' hUV (fun r _ ↦ h₁ r)
  have := Module.finitePresentation_of_finite R (Cohomology L.obj 0)
  have : Module.Projective R (Cohomology L.obj 0) :=
    Module.Flat.projective_of_finitePresentation
  have hRank (r : PrimeSpectrum R) : rankAtStalk (Cohomology L.obj 0) r = 1 := by
    rw [← r.asIdeal.finrank_fiber_eq_rankAtStalk,
      ← finrank_cohomology_zero_pullback_eq_finrank_fiber r (IsPullback.of_hasPullback f
      (Spec.algebraMap R r.asIdeal.ResidueField)) L.obj hU hV hUV' hUV]
    exact h₀ r
  have : Module.Invertible R (Cohomology L.obj 0) := Module.Invertible.of_rankAtStalk_eq_one hRank
  let F := (Scheme.Modules.pushforward f).obj L.obj
  have : F.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward L.obj f
  let e := (f).cohomologyZeroPushforwardBaseLinearEquiv (R := R) L.obj
  have : Module.Invertible R (Cohomology F 0) := Module.Invertible.congr e.symm
  exact isInvertible_sheaf_of_invertible_sections F

include π h₁ in
/-- The actual nonspecial direct image commutes with arbitrary affine base
change even when the test ring is non-Noetherian or the map is nonflat. -/
theorem isIso_nonspecial_pushforwardBaseChange_of_finite_to_projectiveLine
    {A : Type u} [CommRing A] [Algebra R A]
    {Y : Scheme.{u}} [Y.Over (Spec (.of A))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of A)) f (Spec.algebraMap R A)) :
    IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app L.obj) := by
  have : IsProper f := isProper_of_finite_to_projectiveLine π
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  have : Module.Finite R (Cohomology L.obj 1) :=
    finite_cohomology_of_isFinite_to_projectiveLine R π L.obj 1
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_affine_opens_of_affine_to_projectiveLine π
  have hUV' := hU.inf hV
  have : Module.Flat R (((sectionsBasePresheafFunctor R).obj L.obj).obj (op (U ⊓ V))) :=
    flat_sections_of_flat_stalk R L.obj hUV' (fun x ↦ invertibleSheaf_flat_baseStalk L x.val)
  have : Subsingleton (Cohomology L.obj 1) :=
    (subsingleton_cohomology_one_iff_forall_isMaximal L.obj hU hV hUV' hUV).mpr
      (fun r _ ↦ h₁ r)
  exact isIso_pushforwardBaseChange_of_bijective_cohomology_zero H L.obj
    (bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
      H L.obj hU hV hUV' hUV)

end Cohomology

#print axioms exists_two_affine_opens_of_affine_to_projectiveLine
#print axioms isOpen_nonspecial_rank_one_of_finite_to_projectiveLine
#print axioms isInvertible_nonspecial_pushforward_of_finite_to_projectiveLine
#print axioms isIso_nonspecial_pushforwardBaseChange_of_finite_to_projectiveLine

end
end GonalityDensity
