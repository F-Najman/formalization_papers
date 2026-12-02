import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Picard
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
import TauCeti.FieldTheory.FunctionField.Gonality.Basic

/-!
# Gonality via pencils on regular proper curves

The comparison with pencils and the good-reduction specialization inequality of
Filip Najman's *Lower bounds for the gonality and the minimum density degree of modular curves*,
equation (2.1), at the level of a regular projective model.

Check with `lake env lean /path/to/GonalitySpecialization.lean` in a built Tau Ceti checkout
at commit 0f7badd622bda95ada899548faae284fd15f0cde (Lean 4.37.0-rc1).
-/

open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.Scheme.Modules CategoryTheory.Limits

namespace GonalitySpecialization

universe u

noncomputable section

section Curve

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsRegular X]

private local instance (x : CodimensionOnePoint X) :
    IsDiscreteValuationRing (X.presheaf.stalk (x : X)) :=
  IsNormalScheme.isDiscreteValuationRing_stalk _ x.property

private abbrev divisorEquiv [X.IsSeparated] :=
  SchemeWeilDivisor.equivFunctionFieldDivisor
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X))

set_option maxHeartbeats 700000

/-- A regular proper curve has a line bundle of degree equal to gonality
with at least two independent global sections. -/
theorem exists_gonal_pencil :
    ∃ L : InvertibleSheaf X, L.eulerDegree k = gonality k X.functionField ∧
      2 ≤ Module.finrank k (Cohomology L.obj 0) := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  let e := divisorEquiv (X := X) k
  obtain ⟨D, -, hD, hdim⟩ :=
    exists_nonneg_and_degree_eq_gonality_and_two_le_dim (Scheme.IsCurveOver.isFunctionField (k := k) (X := X))
  let A := e.symm D
  let L := SchemeWeilDivisor.toInvertibleSheaf (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)) A
  refine ⟨L, ?_, ?_⟩
  · rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X))
      (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)) A))]
    exact (SchemeWeilDivisor.relativeDegree_equivFunctionFieldDivisor_symm
      (Scheme.IsCurveOver.valuativeCriterion_existence k X)
      (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)) D).trans hD
  · change 2 ≤ Module.finrank k (Cohomology
      (SchemeWeilDivisor.toInvertibleSheaf (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)) A).obj 0)
    rw [SchemeWeilDivisor.toInvertibleSheaf_obj,
      SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim
        (Scheme.IsCurveOver.valuativeCriterion_existence k X) (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X))]
    change 2 ≤ Divisor.dim (e (e.symm D))
    rwa [e.apply_symm_apply]

/-- With exact constants, a pencil on a line bundle bounds the curve's gonality
by that line bundle's degree. -/
theorem gonality_le_eulerDegree_of_two_sections
    (hk : IsIntegrallyClosedIn k X.functionField) (L : InvertibleSheaf X)
    (hL : 2 ≤ Module.finrank k (Cohomology L.obj 0)) :
    (gonality k X.functionField : ℤ) ≤ L.eulerDegree k := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  obtain ⟨D, hD⟩ := SchemeWeilDivisor.toLineBundleClass_surjective
    (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)) (LineBundleClass.mk L)
  obtain ⟨iso⟩ := (SchemeWeilDivisor.toLineBundleClass_eq_mk_iff
    (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X))).mp hD
  let i : L.obj ≅ SchemeWeilDivisor.sheaf D :=
    iso.symm ≪≫ eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj
      (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)) D)
  rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k
    (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)) i,
    ← SchemeWeilDivisor.degree_equivFunctionFieldDivisor
      (Scheme.IsCurveOver.valuativeCriterion_existence k X) (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X))]
  apply gonality_le_degree (Scheme.IsCurveOver.isFunctionField (k := k) (X := X)) hk
  rw [← SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim
    (Scheme.IsCurveOver.valuativeCriterion_existence k X) (Scheme.IsCurveOver.coheight_le_one (k := k) (X := X))]
  exact hL.trans_eq (cohomologyBaseLinearEquivOfIso k i 0).finrank_eq

end Curve

section Family

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

private abbrev residueSpec (p : PrimeSpectrum R) :
    Spec (.of p.asIdeal.ResidueField) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))

/-- The scheme fiber over the residue field of a prime of the base. -/
abbrev primeFiber (X : Scheme.{u}) [X.Over (Spec (.of R))] (p : PrimeSpectrum R) :=
  pullback (X ↘ Spec (.of R)) (residueSpec p)

private abbrev fiberMap (p : PrimeSpectrum R) : primeFiber X p ⟶ X :=
  pullback.fst (X ↘ Spec (.of R)) (residueSpec p)

private abbrev fiberLineBundle (L : InvertibleSheaf X) (p : PrimeSpectrum R) :
    InvertibleSheaf (primeFiber X p) :=
  (InvertibleSheaf.pullback (fiberMap p)).obj L

variable [IsNoetherianRing R]
  [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- In a proper flat curve family, the degree of an extending line bundle stays constant and
the dimension of its global sections can only increase under specialization. The hypotheses
are the flat-stalk, cohomology finiteness, and vanishing conditions of the two cohomology
theorems over the base. -/
theorem pencil_specializes [IsDomain R] [CompactSpace X] (L : InvertibleSheaf X)
    (hflat : ∀ M : InvertibleSheaf X, ∀ x : X, Module.Flat R (M.obj.presheaf.stalk x))
    (hfin : ∀ M : InvertibleSheaf X, ∀ n, Module.Finite R (Cohomology M.obj n))
    (hvan : ∀ M : InvertibleSheaf X, ∀ (p : PrimeSpectrum R) (n : ℕ), 2 ≤ n →
      Subsingleton (Cohomology (fiberLineBundle M p).obj n))
    {η s : PrimeSpectrum R} (hηs : η ⤳ s) :
    (fiberLineBundle L s).eulerDegree s.asIdeal.ResidueField =
        (fiberLineBundle L η).eulerDegree η.asIdeal.ResidueField ∧
      Module.finrank η.asIdeal.ResidueField (Cohomology (fiberLineBundle L η).obj 0) ≤
        Module.finrank s.asIdeal.ResidueField (Cohomology (fiberLineBundle L s).obj 0) := by
  have hχ (M : InvertibleSheaf X) (p q : PrimeSpectrum R) :
      eulerCharBelow p.asIdeal.ResidueField (primeFiber X p) (fiberLineBundle M p).obj 2 =
        eulerCharBelow q.asIdeal.ResidueField (primeFiber X q) (fiberLineBundle M q).obj 2 := by
    have hconstant := isLocallyConstant_eulerCharBelow_fiber M.obj (hflat M) (hfin M) 2 (hvan M)
    exact hconstant.apply_eq_of_preconnectedSpace p q
  refine ⟨?_, ?_⟩
  · rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def,
      ← eulerCharBelow_congr s.asIdeal.ResidueField (InvertibleSheaf.pullbackTrivialObjIso (fiberMap s)) 2,
      ← eulerCharBelow_congr η.asIdeal.ResidueField (InvertibleSheaf.pullbackTrivialObjIso (fiberMap η)) 2]
    exact congrArg₂ (· - ·) (hχ L s η) (hχ (InvertibleSheaf.trivial X) s η)
  · let dim (p : PrimeSpectrum R) :=
      Module.finrank p.asIdeal.ResidueField (Cohomology (fiberLineBundle L p).obj 0)
    have hupper : UpperSemicontinuous dim :=
      upperSemicontinuous_finrank_cohomology_fiber L.obj (hflat L) (hfin L) 0
    have hmem : η ∈ dim ⁻¹' Set.Ici (dim η) := Set.mem_preimage.mpr (Set.mem_Ici.mpr le_rfl)
    exact hηs.mem_closed (hupper.isClosed_preimage (dim η)) hmem

/-- The gonality inequality over a regular integral model when the generic fiber is open
and the cohomological hypotheses for specializing pencils hold. -/
theorem gonality_le_of_regular_model [IsDomain R] [IsIntegral X] [IsNoetherian X] [IsRegular X]
    {η s : PrimeSpectrum R} (hηs : η ⤳ s) [IsOpenImmersion (fiberMap (X := X) η)]
    [(primeFiber X η).IsCurveOver η.asIdeal.ResidueField] [IsRegular (primeFiber X η)]
    [(primeFiber X s).IsCurveOver s.asIdeal.ResidueField] [IsRegular (primeFiber X s)]
    (hdim : ∀ x : X, coheight x ≤ 2)
    (hconst : IsIntegrallyClosedIn s.asIdeal.ResidueField (primeFiber X s).functionField)
    (hflat : ∀ M : InvertibleSheaf X, ∀ x : X, Module.Flat R (M.obj.presheaf.stalk x))
    (hfin : ∀ M : InvertibleSheaf X, ∀ n, Module.Finite R (Cohomology M.obj n))
    (hvan : ∀ M : InvertibleSheaf X, ∀ (p : PrimeSpectrum R) (n : ℕ), 2 ≤ n →
      Subsingleton (Cohomology (fiberLineBundle M p).obj n)) :
    gonality s.asIdeal.ResidueField (primeFiber X s).functionField ≤
      gonality η.asIdeal.ResidueField (primeFiber X η).functionField := by
  obtain ⟨L, hLdeg, hLdim⟩ := exists_gonal_pencil η.asIdeal.ResidueField (X := primeFiber X η)
  obtain ⟨A, hA⟩ := LineBundleClass.pullback_surjective_of_isOpenImmersion_of_isRegular
    (fiberMap (X := X) η) hdim (LineBundleClass.mk L)
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective A
  rw [LineBundleClass.pullback_mk] at hA
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hA
  have hdimη : 2 ≤ Module.finrank η.asIdeal.ResidueField (Cohomology (fiberLineBundle M η).obj 0) :=
    hLdim.trans_eq (cohomologyBaseLinearEquivOfIso η.asIdeal.ResidueField e.symm 0).finrank_eq
  obtain ⟨hdeg, hsec⟩ := pencil_specializes M hflat hfin hvan hηs
  have hdegη : (fiberLineBundle M η).eulerDegree η.asIdeal.ResidueField = L.eulerDegree η.asIdeal.ResidueField := by
    rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk, hA]
  have hh := gonality_le_eulerDegree_of_two_sections s.asIdeal.ResidueField hconst
    (fiberLineBundle M s) (hdimη.trans hsec)
  rw [hdeg, hdegη, hLdeg] at hh
  exact_mod_cast hh

/-- Specialization for a projective regular model with regular integral curve fibers.
Flatness on the structure stalks suffices, since line-bundle stalks are free of rank one. -/
theorem gonality_le_of_projective_regular_model [IsDomain R] [IsIntegral X]
    [IsNoetherian X] [IsRegular X] [X.IsProjectiveOver R]
    {η s : PrimeSpectrum R} (hηs : η ⤳ s) [IsOpenImmersion (fiberMap (X := X) η)]
    (hcurve : ∀ p : PrimeSpectrum R, (primeFiber X p).IsCurveOver p.asIdeal.ResidueField)
    (hregular : ∀ p : PrimeSpectrum R, IsRegular (primeFiber X p))
    (hdim : ∀ x : X, coheight x ≤ 2)
    (hconst : letI := (hcurve s).toIsIntegral
      IsIntegrallyClosedIn s.asIdeal.ResidueField (primeFiber X s).functionField)
    (hflat : ∀ x : X, Module.Flat R (X.presheaf.stalk x)) :
    letI := (hcurve η).toIsIntegral
    letI := (hcurve s).toIsIntegral
    gonality s.asIdeal.ResidueField (primeFiber X s).functionField ≤
      gonality η.asIdeal.ResidueField (primeFiber X η).functionField := by
  have := hcurve η
  have := hcurve s
  have := hregular η
  have := hregular s
  apply gonality_le_of_regular_model (X := X) hηs hdim hconst
  · intro M x
    have := hflat x
    have := M.property
    exact Module.Flat.of_linearEquiv
      ((nonempty_linearEquiv_stalk_of_isInvertible M.obj x).some.symm.restrictScalars R)
  · intro M n
    have := M.property
    exact finite_cohomology_of_isProjectiveOver R M.obj n
  · intro M p n hn
    have := hcurve p
    have := hregular p
    let L := fiberLineBundle M p
    have := L.property
    have (x : CodimensionOnePoint (primeFiber X p)) :
        IsDiscreteValuationRing ((primeFiber X p).presheaf.stalk (x : primeFiber X p)) :=
      IsNormalScheme.isDiscreteValuationRing_stalk _ x.property
    exact subsingleton_cohomology_of_two_le_of_isCurveOver p.asIdeal.ResidueField L.obj n hn

/-- Gonality decreases from the generic to the closed fiber of a projective regular model
over a discrete valuation ring with geometrically integral closed fiber. -/
theorem gonality_le_of_dvr_model [IsDomain R] [IsDiscreteValuationRing R]
    [IsIntegral X] [IsNoetherian X] [IsRegular X] [X.IsProjectiveOver R]
    (hcurve : ∀ p : PrimeSpectrum R, (primeFiber X p).IsCurveOver p.asIdeal.ResidueField)
    (hregular : ∀ p : PrimeSpectrum R, IsRegular (primeFiber X p))
    (hdim : ∀ x : X, coheight x ≤ 2)
    (hflat : ∀ x : X, Module.Flat R (X.presheaf.stalk x))
    [GeometricallyIntegral (primeFiber X (IsLocalRing.closedPoint R) ↘
      Spec (.of (IsLocalRing.closedPoint R).asIdeal.ResidueField))] :
    let η : PrimeSpectrum R := ⊥
    let s := IsLocalRing.closedPoint R
    letI := (hcurve η).toIsIntegral
    letI := (hcurve s).toIsIntegral
    gonality s.asIdeal.ResidueField (primeFiber X s).functionField ≤
      gonality η.asIdeal.ResidueField (primeFiber X η).functionField := by
  dsimp only
  let η : PrimeSpectrum R := ⊥
  let s := IsLocalRing.closedPoint R
  have hηs : η ⤳ s := (PrimeSpectrum.le_iff_specializes η s).mp bot_le
  have : IsOpenImmersion (fiberMap (X := X) η) :=
    isOpenImmersion_genericFiberι R ((⊥ : Ideal R).ResidueField) (X ↘ Spec (.of R))
  have : (primeFiber X s).IsCurveOver s.asIdeal.ResidueField := hcurve s
  exact gonality_le_of_projective_regular_model hηs hcurve hregular hdim
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral hflat

end Family

#print axioms pencil_specializes
#print axioms gonality_le_of_regular_model
#print axioms gonality_le_of_projective_regular_model
#print axioms gonality_le_of_dvr_model
#print axioms exists_gonal_pencil
#print axioms gonality_le_eulerDegree_of_two_sections

end
end GonalitySpecialization
