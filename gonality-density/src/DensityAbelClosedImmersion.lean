import DensityAbelFamily
import Lemma43Intersection
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.Grassmannian.Points
import TauCeti.AlgebraicGeometry.Grassmannian.RankOne
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# The low-gonality closed-immersion criterion for an Abel morphism

The scheme-theoretic fibre identification with the complete linear system is made explicit.
The dimension bound for global sections, the projective spaces of rank zero and one, and the
closed-immersion criterion are proved in the Tau Ceti scheme API.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

section GeometricFibres

variable {X Y : Scheme.{u}}

/-- The algebraically closed residue field at a point of a target scheme. -/
abbrev geometricResidueField (y : Y) := AlgebraicClosure (Y.residueField y)

/-- The geometric point over a scheme point, with coefficients in the algebraic closure
of the residue field. -/
def residueFieldExtension (y : Y) :
    Spec (.of (geometricResidueField y)) ⟶ Spec (Y.residueField y) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) (geometricResidueField y)))

/-- The scheme-theoretic geometric fibre obtained by extending the residue-field fibre. -/
abbrev geometricFiberMap (f : X ⟶ Y) (y : Y) :=
  pullback.snd (f.fiberToSpecResidueField y) (residueFieldExtension y)

/-- For a proper morphism, closed immersions on every geometric fibre imply a closed immersion.
This applies to geometric fibres that are either empty or a reduced rational point. -/
theorem isClosedImmersion_of_geometricFibres (f : X ⟶ Y) [IsProper f]
    (h : ∀ y : Y, IsClosedImmersion (geometricFiberMap f y)) : IsClosedImmersion f := by
  have hκ (y : Y) : IsClosedImmersion (f.fiberToSpecResidueField y) := by
    let e := residueFieldExtension y
    refine MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @IsClosedImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (g := e) ?_ (h y)
    change (Surjective e ∧ Flat e) ∧ QuasiCompact e
    change (Surjective (residueFieldExtension y) ∧ Flat (residueFieldExtension y)) ∧
      QuasiCompact (residueFieldExtension y)
    unfold residueFieldExtension
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have : FormallyUnramified f :=
    FormallyUnramified.of_formallyUnramified_fiberToSpecResidueField f fun y ↦ by
      have := hκ y
      infer_instance
  have hbase (K : Type u) [Field K] (s : Spec (.of K) ⟶ Y) :
      IsClosedImmersion (pullback.snd f s) := by
    rw [← Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y s]
    exact MorphismProperty.pullback_snd_comp (P := @IsClosedImmersion) f _ _ (hκ _)
  have hinj : UniversallyInjective f := by
    apply ((tfae_universallyInjective f).out 2 1).mp
    intro K _ a b hab
    let s := a ≫ f
    let a' : Spec (.of K) ⟶ pullback f s := pullback.lift a (𝟙 _) (by simp [s])
    let b' : Spec (.of K) ⟶ pullback f s := pullback.lift b (𝟙 _) (by simpa [s] using hab.symm)
    have := hbase K s
    have heq : a' = b' := (cancel_mono (pullback.snd f s)).mp (by simp [a', b'])
    simpa [a', b'] using congrArg (· ≫ pullback.fst f s) heq
  exact (IsClosedImmersion.iff_isProper_and_mono f).mpr
    ⟨inferInstance, (FormallyUnramified.mono_iff_universallyInjective f).mpr hinj⟩

end GeometricFibres

section ProjectiveSpace

open TauCeti.SymmetricAlgebra

/-- The projective space of quotients of a vector space of dimension at most one is a closed
subscheme of its base field. In dimension zero it is empty, and in dimension one it is the
reduced point. -/
theorem isClosedImmersion_projectiveSpace_of_finrank_le_one (K V : Type u) [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (h : Module.finrank K V ≤ 1) :
    IsClosedImmersion (projToSpec K V) := by
  rcases Nat.eq_zero_or_pos (Module.finrank K V) with hz | hp
  · have : Subsingleton V := Module.finrank_zero_iff.mp hz
    have hspan : Submodule.span K ({(0 : V)} : Set V) = ⊤ := by
      ext v
      rw [Subsingleton.elim v 0]
      simp
    have hopen := basicOpen_ι_eq_top K V hspan
    simp only [map_zero, Proj.basicOpen_zero] at hopen
    have : IsEmpty (Proj (homogeneousSubmodule K V)) := ⟨fun x ↦ by
      have hx : x ∈ (⊤ : (Proj (homogeneousSubmodule K V)).Opens) := trivial
      rw [← hopen] at hx
      exact hx⟩
    infer_instance
  · have hdim : Module.finrank K V = 1 := le_antisymm h hp
    have hG : IsIso (Module.Grassmannian.toSpec K V 1) :=
      Module.Grassmannian.isIso_toSpec_of_rankAtStalk_eq (R := K) (M := V) (by simp [hdim])
    have he := Module.Grassmannian.toProjIso_inv_toSpec (R := K) (M := V)
    rw [← he]
    infer_instance

end ProjectiveSpace

section NoPencil

variable {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]
  [C.IsCurveOver K] [Smooth (C ↘ Spec (.of K))]

/-- Any line bundle of degree below gonality has at most one independent global section. -/
theorem finrank_globalSections_le_one_of_degree_lt_gonality
    (hK : IsIntegrallyClosedIn K C.functionField) (L : InvertibleSheaf C)
    (hL : L.eulerDegree K < gonality K C.functionField) :
    Module.finrank K (Scheme.Modules.Cohomology L.obj 0) ≤ 1 := by
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have : C.IsSeparated := Scheme.IsSeparated.of_isSeparated (C ↘ Spec (.of K))
  have (x : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (x : C)) :=
    isDiscreteValuationRing_stalk_of_smooth K x
  have := finiteDimensional_cohomology_one_trivial_of_isCurveOver K C
  let hdim := Scheme.IsCurveOver.coheight_le_one (k := K) (X := C)
  let hproper := Scheme.IsCurveOver.valuativeCriterion_existence K C
  obtain ⟨D, hD⟩ := SchemeWeilDivisor.toLineBundleClass_surjective hdim (LineBundleClass.mk L)
  obtain ⟨e⟩ := (SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hdim).mp hD
  have e' : SchemeWeilDivisor.sheaf D ≅ L.obj :=
    (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim D).symm).trans e
  rw [← Scheme.Modules.finrank_cohomology_congr K e' 0,
    SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim hproper hdim]
  apply Divisor.dim_le_one_of_degree_lt_gonality (Scheme.IsCurveOver.isFunctionField (k := K)) hK
  rw [SchemeWeilDivisor.degree_equivFunctionFieldDivisor,
    ← LineBundleClass.eulerDegree_toLineBundleClass K hdim D, hD, LineBundleClass.eulerDegree_mk]
  exact hL

end NoPencil

section AbelFibres

variable {K : Type u} [Field K] {C : Scheme.{u}} (f : C ⟶ Spec (.of K))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
  {P : Scheme.{u}} (π : P ⟶ Spec (.of K))

/-- The base change of the curve to the coefficient field of the geometric point of `P`. -/
abbrev curveOverGeometricPoint (y : P) :=
  pullback f (residueFieldExtension y ≫ P.fromSpecResidueField y ≫ π)

local instance (y : P) : (curveOverGeometricPoint f π y).Over
    (Spec (.of (geometricResidueField y))) := ⟨pullback.snd _ _⟩

local instance (y : P) : SmoothOfRelativeDimension 1
    (curveOverGeometricPoint f π y ↘ Spec (.of (geometricResidueField y))) := by
  change SmoothOfRelativeDimension 1 (pullback.snd f _)
  infer_instance

local instance (y : P) : GeometricallyIntegral
    (curveOverGeometricPoint f π y ↘ Spec (.of (geometricResidueField y))) := by
  change GeometricallyIntegral (pullback.snd f _)
  infer_instance

local instance (y : P) : IsIntegral (curveOverGeometricPoint f π y) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd f _)

local instance (y : P) : (curveOverGeometricPoint f π y).IsCurveOver (geometricResidueField y) := by
  have : IsProper (curveOverGeometricPoint f π y ↘ Spec (.of (geometricResidueField y))) := by
    change IsProper (pullback.snd f _)
    infer_instance
  exact Scheme.IsCurveOver.of_smooth (geometricResidueField y) (curveOverGeometricPoint f π y)

variable {H : Scheme.{u}} (β : H ⟶ P) (d : ℕ)

/-- The scheme-theoretic complete-linear-system description needed for the Abel map.
A nonempty geometric fibre is the projective space of the dual of global sections of a
line bundle of degree `d` on the geometric curve. -/
def AbelGeometricLinearSystemFibres : Prop :=
  ∀ y : P, IsEmpty ↥(pullback (β.fiberToSpecResidueField y) (residueFieldExtension y)) ∨
    ∃ L : InvertibleSheaf (curveOverGeometricPoint f π y), L.eulerDegree (geometricResidueField y) = d ∧
      Nonempty (Arrow.mk (geometricFiberMap β y) ≅
        Arrow.mk (TauCeti.SymmetricAlgebra.projToSpec (geometricResidueField y)
          (Module.Dual (geometricResidueField y) (Scheme.Modules.Cohomology L.obj 0))))

/-- A proper Abel morphism is a closed immersion below geometric gonality, once its geometric
fibres are identified scheme-theoretically with complete linear systems. -/
theorem isClosedImmersion_of_abelGeometricLinearSystemFibres [IsProper β]
    (hgon : ∀ y : P, d < gonality (geometricResidueField y)
      (curveOverGeometricPoint f π y).functionField)
    (hlin : AbelGeometricLinearSystemFibres f π β d) : IsClosedImmersion β := by
  apply isClosedImmersion_of_geometricFibres
  intro y
  obtain hEmpty | ⟨L, hL, ⟨e⟩⟩ := hlin y
  · let _ := hEmpty
    infer_instance
  · let Ω := geometricResidueField y
    let CΩ := curveOverGeometricPoint f π y
    have : Smooth (CΩ ↘ Spec (.of Ω)) :=
      SmoothOfRelativeDimension.smooth 1 (CΩ ↘ Spec (.of Ω))
    have (x : CodimensionOnePoint CΩ) : IsDiscreteValuationRing (CΩ.presheaf.stalk (x : CΩ)) :=
      isDiscreteValuationRing_stalk_of_smooth Ω x
    have hK := isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := Ω) (X := CΩ)
    have hLt : L.eulerDegree Ω < gonality Ω CΩ.functionField := by
      rw [hL]
      exact_mod_cast hgon y
    have h0 := finrank_globalSections_le_one_of_degree_lt_gonality hK L hLt
    have := InvertibleSheaf.finiteDimensional_cohomology_zero Ω
      (Scheme.IsCurveOver.coheight_le_one (k := Ω)) L
    apply (MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion) e).mpr
    apply isClosedImmersion_projectiveSpace_of_finrank_le_one
    rwa [Subspace.dual_finrank_eq]

section EffectiveAbel

variable [RelativeDimensionLE 1 f]
  [HasPicardScheme f] {d} {D : Over (Spec (.of K))} [IsProper D.hom]
  [IsSeparated (picardScheme f).hom]
  (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)

/-- The actual Abel morphism representing effective Cartier divisors is a closed immersion
below geometric gonality, provided the scheme-theoretic fibre comparison is available. -/
theorem isClosedImmersion_effectiveDivisorAbelMorphism_of_geometric_gonality
    (hgon : ∀ y : (picardScheme f).left, d < gonality (geometricResidueField y)
      (curveOverGeometricPoint f (picardScheme f).hom y).functionField)
    (hlin : AbelGeometricLinearSystemFibres f (picardScheme f).hom
      (effectiveDivisorAbelMorphism f e).left d) :
    IsClosedImmersion (effectiveDivisorAbelMorphism f e).left := by
  let β := effectiveDivisorAbelMorphism f e
  have : IsProper (β.left ≫ (picardScheme f).hom) := Over.w β ▸ inferInstanceAs (IsProper D.hom)
  have : IsProper β.left := IsProper.of_comp _ (picardScheme f).hom
  exact isClosedImmersion_of_abelGeometricLinearSystemFibres f (picardScheme f).hom β.left d hgon hlin

end EffectiveAbel

end AbelFibres

#print axioms isClosedImmersion_of_geometricFibres
#print axioms isClosedImmersion_projectiveSpace_of_finrank_le_one
#print axioms finrank_globalSections_le_one_of_degree_lt_gonality
#print axioms isClosedImmersion_of_abelGeometricLinearSystemFibres
#print axioms isClosedImmersion_effectiveDivisorAbelMorphism_of_geometric_gonality

end

end GonalityDensity
