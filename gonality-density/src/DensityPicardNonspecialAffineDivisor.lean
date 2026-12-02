import DensityPicardNonspecialUniversal
import DensityPicardCanonicalEvaluation
import DensityPicardEvaluationClass

/-!
# Nonspecial evaluation on a Noetherian affine test

On a smooth proper geometrically integral family finite over the projective
line, the counit of a nonspecial rank-one line bundle gives a finite flat
relative effective Cartier divisor. The base ring can have nilpotents.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme Scheme.Modules
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
  {X : Scheme.{u}} [X.Over (Spec (.of A))]
  [IsProper (X ↘ Spec (.of A))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of A))]
  [GeometricallyIntegral (X ↘ Spec (.of A))]
  (π : X ⟶ projectiveLine A) [IsFinite π] [π.IsOver (Spec (.of A))]

local notation "f" => X ↘ Spec (CommRingCat.of A)

local instance (p : PrimeSpectrum A) :
    (projectiveResidueFiber (X := X) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
  ⟨pullback.snd f (Spec.algebraMap A p.asIdeal.ResidueField)⟩

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule
include π

set_option backward.isDefEq.respectTransparency false in
/-- The nonspecial rank-one evaluation counit is nonzero on every residue fibre. -/
theorem nonspecial_counit_nonzero_on_residue_fibres_of_finite_to_projectiveLine
    (L : InvertibleSheaf X) (hN : ∀ p : PrimeSpectrum A, IsNonspecialRankOneAt f L.obj p)
    (p : PrimeSpectrum A) :
    (Scheme.Modules.pullback ((f).fiberι p)).map ((pullbackPushforwardAdjunction f).counit.app L.obj) ≠ 0 := by
  have : Flat f := inferInstance
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  have : Module.Finite A (Cohomology L.obj 1) :=
    finite_cohomology_of_isFinite_to_projectiveLine A π L.obj 1
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_affine_opens_of_affine_to_projectiveLine π
  have hInter := hU.inf hV
  have : Module.Flat A (((sectionsBasePresheafFunctor A).obj L.obj).obj (op (U ⊓ V))) :=
    flat_sections_of_flat_stalk A L.obj hInter (fun z ↦ invertibleSheaf_flat_baseStalk L z.val)
  have hN' (r : PrimeSpectrum A) := (isNonspecialRankOneAt_spec_iff L.obj r).mp (hN r)
  have : Subsingleton (Cohomology L.obj 1) :=
    (subsingleton_cohomology_one_iff_forall_isMaximal L.obj hU hV hInter hUV).mpr
      (fun r _ ↦ (hN' r).2)
  let b := Spec.algebraMap A p.asIdeal.ResidueField
  let g := projectiveResidueFiberMap (X := X) p
  let E := projectiveResidueFiber (X := X) p
  have H : IsPullback g (E ↘ Spec (.of p.asIdeal.ResidueField)) f b :=
    IsPullback.of_hasPullback _ _
  have : Nontrivial (Cohomology ((Scheme.Modules.pullback g).obj L.obj) 0) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) (hN' p).1
  have hn := pullback_counit_ne_zero_of_surjective_cohomology_zero H L.obj
    (bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
      H L.obj hU hV hInter hUV).surjective
  let j := Spec.map (Scheme.Spec.residueFieldIso (.of A) p).hom
  have hj : j ≫ (Spec (.of A)).fromSpecResidueField p = b := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of A) p,
      ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  let a : E ⟶ (f).fiber p :=
    pullback.map f b f ((Spec (.of A)).fromSpecResidueField p) (𝟙 X) j
      (𝟙 (Spec (.of A))) (by simp) (by simpa using hj.symm)
  have ha : a ≫ (f).fiberι p = g := by
    change pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst _ _ = pullback.fst _ _
    simp
  intro hz
  apply hn
  rw [← ha, pullback_comp_map_eq_zero_iff, hz, Functor.map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical evaluation is a Cartier divisor of the line bundle's Euler
degree on each fibre, over any Noetherian affine test. -/
theorem exists_finite_flat_nonspecial_evaluation_divisor_of_finite_to_projectiveLine
    (L : InvertibleSheaf X) (hN : ∀ p : PrimeSpectrum A, IsNonspecialRankOneAt f L.obj p) :
    ∃ hP : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of A))
        ((pushforward f).obj L.obj),
      let I := abelEvaluationZeroIdeal f L hP
      I.IsRelativeEffectiveCartier f ∧ IsFinite (I.subschemeι ≫ f) ∧
        Flat (I.subschemeι ≫ f) ∧
        ∀ p : Spec (.of A), let _ := (f).fiberOverSpecResidueField p
          ((I.subschemeι ≫ f).finrank p : ℤ) =
            LineBundleClass.eulerDegree ((Spec (.of A)).residueField p)
              (LineBundleClass.pullback ((f).fiberι p) (LineBundleClass.mk L)) := by
  have : Flat f := inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hN' (r : PrimeSpectrum A) := (isNonspecialRankOneAt_spec_iff L.obj r).mp (hN r)
  let hP := isInvertible_nonspecial_pushforward_of_finite_to_projectiveLine π L
    (fun p ↦ (hN' p).2) (fun p ↦ (hN' p).1)
  let N : InvertibleSheaf (Spec (.of A)) := ⟨(pushforward f).obj L.obj, hP⟩
  let P := (InvertibleSheaf.pullback f).obj N
  let φ : P.obj ⟶ L.obj := (pullbackPushforwardAdjunction f).counit.app L.obj
  let T := InvertibleSheaf.tensorProduct P L.dual
  let ψ : T.obj ⟶ 𝟙_ X.Modules := InvertibleSheaf.twistedToUnit P L φ
  have hψ (p : Spec (.of A)) :
      (Scheme.Modules.pullback ((f).fiberι p)).map ψ ≫
        (Scheme.Modules.pullbackObjUnitIso ((f).fiberι p)).hom ≠ 0 :=
    pullback_twistedToUnit_ne_zero ((f).fiberι p) P L φ
      (nonspecial_counit_nonzero_on_residue_fibres_of_finite_to_projectiveLine π L hN p)
  have hI := isRelativeEffectiveCartier_imageIdealSheaf_of_fibrewise_nonzero f T ψ hψ
  refine ⟨hP, hI, hI.isFinite, hI.flat, ?_⟩
  intro p
  let _ := (f).fiberOverSpecResidueField p
  have hbase : LineBundleClass.pullback ((f).fiberι p) (LineBundleClass.mk P) = 1 := by
    change LineBundleClass.pullback ((f).fiberι p)
      (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj N)) = 1
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, (f).fiber_fac,
      ← LineBundleClass.pullback_comp]
    have hN' : LineBundleClass.pullback ((Spec (.of A)).fromSpecResidueField p)
        (LineBundleClass.mk N) = 1 := Subsingleton.elim _ _
    rw [hN', LineBundleClass.pullback_one]
  have hT : LineBundleClass.pullback ((f).fiberι p) (LineBundleClass.mk T) =
      (LineBundleClass.pullback ((f).fiberι p) (LineBundleClass.mk L))⁻¹ := by
    change LineBundleClass.pullback ((f).fiberι p)
      (LineBundleClass.mk (InvertibleSheaf.tensorProduct P L.dual)) = _
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_inv, hbase, one_mul]
  have hrank := finrank_evaluation_divisor_eq_eulerDegree f T ψ hψ p
  rw [hT, inv_inv] at hrank
  exact hrank.symm

#print axioms nonspecial_counit_nonzero_on_residue_fibres_of_finite_to_projectiveLine
#print axioms exists_finite_flat_nonspecial_evaluation_divisor_of_finite_to_projectiveLine

end
end GonalityDensity
