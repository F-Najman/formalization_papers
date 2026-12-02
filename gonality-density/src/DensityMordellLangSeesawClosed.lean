import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.Cohomology.ConstantField
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import Mathlib.RingTheory.Flat.Localization

/-!
# The closed trivial-fibre locus for the theorem of the cube

An invertible sheaf on a proper integral scheme over a field is trivial
if both it and its dual have a nonzero section. Applying degree-zero
semicontinuity to the two sheaves gives the closedness part of see-saw.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem unitHom_ne_zero_of_cohomology_nontrivial {X : Scheme.{u}} (M : X.Modules)
    [Nontrivial (Cohomology M 0)] : ∃ s : 𝟙_ X.Modules ⟶ M, s ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : Cohomology M 0)
  refine ⟨M.unitHomEquivTop.symm (cohomologyZeroEquiv M x), ?_⟩
  intro hz
  have h := congrArg M.unitHomEquivTop hz
  simp only [Equiv.apply_symm_apply, unitHomEquivTop_zero] at h
  exact hx (by simpa using h)

set_option backward.isDefEq.respectTransparency false in
/-- Nonzero global sections of a line bundle and of its dual trivialize the
line bundle on an integral universally closed scheme over a field. -/
theorem lineBundleClass_eq_one_of_nontrivial_cohomology_dual
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [UniversallyClosed f] (L : InvertibleSheaf X)
    (hL : Nontrivial (Cohomology L.obj 0)) (hDual : Nontrivial (Cohomology L.dual.obj 0)) :
    LineBundleClass.mk L = 1 := by
  obtain ⟨s, hs⟩ := unitHom_ne_zero_of_cohomology_nontrivial L.obj
  obtain ⟨t, ht⟩ := unitHom_ne_zero_of_cohomology_nontrivial L.dual.obj
  let eD : L.dual.obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let β : L.dual.obj ⟶ 𝟙_ X.Modules :=
    eD.hom ≫ (Scheme.Modules.dualHomUnitEquiv L.obj).symm s
  have hβ : β ≠ 0 := by
    rwa [Ne, Preadditive.IsIso.comp_left_eq_zero, Equiv.symm_apply_eq,
      Scheme.Modules.dualHomUnitEquiv_zero]
  have hMono : Mono β := L.dual.mono_of_ne_zero_to_unit β hβ
  have hcomp : t ≫ β ≠ 0 := by
    intro hz
    apply ht
    exact (cancel_mono β).mp (hz.trans (zero_comp).symm)
  have hIso : IsIso (t ≫ β) :=
    (t ≫ β).isIso_of_ne_zero_of_isField_of_isInvertible (isField_of_universallyClosed k f) hcomp
  let : Epi β := epi_of_epi t β
  let : IsIso β := isIso_of_mono_of_epi β
  have hDualTriv : LineBundleClass.mk L.dual = 1 := LineBundleClass.mk_eq_one_iff.mpr ⟨asIso β⟩
  simpa only [← LineBundleClass.inv_mk, inv_eq_one] using hDualTriv

set_option backward.isDefEq.respectTransparency false in
private theorem finrank_cohomology_zero_pos_of_lineBundleClass_eq_one
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (CommRingCat.of k))] (L : InvertibleSheaf X)
    (hL : LineBundleClass.mk L = 1) :
    0 < Module.finrank k (Cohomology L.obj 0) := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp hL
  have hFin : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    finiteDimensional_cohomology_zero_trivial_of_universallyClosed k X
  have hNt : Nontrivial (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Module.nontrivial_of_finrank_pos (R := Γ(X, ⊤)) (by simp)
  have hp : 0 < Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    (Module.finrank_pos_iff (R := k) (M := Cohomology (InvertibleSheaf.trivial X).obj 0)).mpr hNt
  let e' := e.trans (InvertibleSheaf.trivialObjIsoUnit X).symm
  rw [(cohomologyBaseLinearEquivOfIso k e' 0).finrank_eq]
  exact hp

set_option backward.isDefEq.respectTransparency false in
/-- Over a field, triviality is detected by positive (H^0) dimensions of
the line bundle and its dual. -/
theorem lineBundleClass_eq_one_iff_finrank_cohomology_dual
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (CommRingCat.of k))] (L : InvertibleSheaf X) :
    LineBundleClass.mk L = 1 ↔
      0 < Module.finrank k (Cohomology L.obj 0) ∧
      0 < Module.finrank k (Cohomology L.dual.obj 0) := by
  constructor
  · intro h
    have h' : LineBundleClass.mk L.dual = 1 := by
      rw [← LineBundleClass.inv_mk, h, inv_one]
    exact ⟨finrank_cohomology_zero_pos_of_lineBundleClass_eq_one (k := k) L h,
      finrank_cohomology_zero_pos_of_lineBundleClass_eq_one (k := k) L.dual h'⟩
  · rintro ⟨hL, hD⟩
    exact lineBundleClass_eq_one_of_nontrivial_cohomology_dual (X ↘ Spec (.of k)) L
      (Module.nontrivial_of_finrank_pos hL) (Module.nontrivial_of_finrank_pos hD)

section Relative

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of R))]

set_option backward.isDefEq.respectTransparency false in
private theorem flat_fromSpecStalk (x : X) : Flat (X.fromSpecStalk x) := by
  let U := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hx : x ∈ U := X.affineCover.covers x
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  have hLoc := hU.isLocalization_stalk ⟨x, hx⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ _ x hx).hom.toAlgebra
  have hGerm : Flat (Spec.map (X.presheaf.germ _ x hx)) := Flat.SpecMap_iff.mpr
    (IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
  infer_instance

private theorem flat_invertibleStalk [Flat (X ↘ Spec (CommRingCat.of R))]
    (L : InvertibleSheaf X) (x : X) : Module.Flat R (L.obj.presheaf.stalk x) := by
  have hFrom := flat_fromSpecStalk x
  have hComp : Flat (X.fromSpecStalk x ≫ X ↘ Spec (CommRingCat.of R)) := inferInstance
  rw [Scheme.fromSpecStalk_comp_over R X x] at hComp
  have hStalk : Module.Flat R (X.presheaf.stalk x) := Flat.SpecMap_iff.mp hComp
  have hL : Module.Flat (X.presheaf.stalk x) (L.obj.presheaf.stalk x) := inferInstance
  exact Module.Flat.trans R (X.presheaf.stalk x) (L.obj.presheaf.stalk x)

private abbrev residueScalarMap (p : PrimeSpectrum R) :
    Spec (CommRingCat.of p.asIdeal.ResidueField) ⟶ Spec (CommRingCat.of R) :=
  Spec.algebraMap R p.asIdeal.ResidueField

private abbrev affineFibre (p : PrimeSpectrum R) : Scheme.{u} :=
  pullback (X ↘ Spec (CommRingCat.of R)) (residueScalarMap p)

private abbrev affineFibreProjection (p : PrimeSpectrum R) :
    affineFibre (X := X) p ⟶ X :=
  pullback.fst _ _

private abbrev affineFibreSheaf (L : InvertibleSheaf X) (p : PrimeSpectrum R) :=
  (InvertibleSheaf.pullback (affineFibreProjection p)).obj L

/-- The points of the affine base at which the given line bundle is trivial
on the scheme-theoretic fibre. -/
def trivialInvertibleFibreLocus (L : InvertibleSheaf X) : Set (PrimeSpectrum R) :=
  {p | LineBundleClass.mk (affineFibreSheaf L p) = 1}

private abbrev fibreZeroDim (M : X.Modules) (p : PrimeSpectrum R) : ℕ :=
  Module.finrank p.asIdeal.ResidueField
    (Cohomology ((Scheme.Modules.pullback (affineFibreProjection p)).obj M) 0)

set_option backward.isDefEq.respectTransparency false in
private theorem mem_trivialInvertibleFibreLocus_iff
    [IsProper (X ↘ Spec (CommRingCat.of R))]
    [GeometricallyIntegral (X ↘ Spec (CommRingCat.of R))]
    (L : InvertibleSheaf X) (p : PrimeSpectrum R) :
    p ∈ trivialInvertibleFibreLocus L ↔
      0 < fibreZeroDim L.obj p ∧ 0 < fibreZeroDim L.dual.obj p := by
  let f := X ↘ Spec (CommRingCat.of R)
  let Y := affineFibre (X := X) p
  let g := affineFibreProjection (X := X) p
  let y : Y ⟶ Spec (CommRingCat.of p.asIdeal.ResidueField) :=
    pullback.snd f (residueScalarMap p)
  let : Y.Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) := ⟨y⟩
  have hYProp : IsProper (Y ↘ Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (IsProper (pullback.snd f (residueScalarMap p)))
  have hYGeo : GeometricallyIntegral y :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd f (residueScalarMap p)))
  have hYInt : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton y
  let Lp := affineFibreSheaf L p
  let Ld := affineFibreSheaf L.dual p
  have hD : LineBundleClass.mk Lp.dual = LineBundleClass.mk Ld := by
    change LineBundleClass.mk (((InvertibleSheaf.pullback g).obj L).dual) =
      LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L.dual)
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hD
  have hd : Module.finrank p.asIdeal.ResidueField (Cohomology Lp.dual.obj 0) =
       fibreZeroDim L.dual.obj p := (cohomologyBaseLinearEquivOfIso _ e 0).finrank_eq
  change LineBundleClass.mk Lp = 1 ↔ _
  rw [lineBundleClass_eq_one_iff_finrank_cohomology_dual (k := p.asIdeal.ResidueField) Lp, hd]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The trivial-fibre locus is closed whenever the flat coherent cohomology
semicontinuity hypotheses are available for the line bundle and its dual. -/
theorem isClosed_trivialInvertibleFibreLocus
    [IsNoetherianRing R] [IsProper (X ↘ Spec (CommRingCat.of R))]
    [GeometricallyIntegral (X ↘ Spec (CommRingCat.of R))]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (L : InvertibleSheaf X)
    (hFlat : ∀ x : X, Module.Flat R (L.obj.presheaf.stalk x))
    (hFlatDual : ∀ x : X, Module.Flat R (L.dual.obj.presheaf.stalk x))
    (hFinite : ∀ n, Module.Finite R (Cohomology L.obj n))
    (hFiniteDual : ∀ n, Module.Finite R (Cohomology L.dual.obj n)) :
    IsClosed (trivialInvertibleFibreLocus (R := R) L) := by
  have hCompact : CompactSpace X :=
    QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (CommRingCat.of R))
  have hc₁ : UpperSemicontinuous (fibreZeroDim L.obj) :=
    upperSemicontinuous_finrank_cohomology_fiber L.obj hFlat hFinite 0
  have hc₂ : UpperSemicontinuous (fibreZeroDim L.dual.obj) :=
    upperSemicontinuous_finrank_cohomology_fiber L.dual.obj hFlatDual hFiniteDual 0
  have hClosed {d : PrimeSpectrum R → ℕ} (hd : UpperSemicontinuous d) :
      IsClosed {p | 0 < d p} := by
    have h := (upperSemicontinuous_iff_isOpen_preimage.mp hd 1).isClosed_compl
    convert h using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iio, not_lt]
    omega
  have he : trivialInvertibleFibreLocus (R := R) L =
      {p | 0 < fibreZeroDim L.obj p} ∩ {p | 0 < fibreZeroDim L.dual.obj p} := by
    ext p
    exact mem_trivialInvertibleFibreLocus_iff (R := R) L p
  rw [he]
  exact (hClosed hc₁).inter (hClosed hc₂)

/-- The trivial-fibre locus of a line bundle on a projective flat family with
geometrically integral fibres is closed over an affine Noetherian base. -/
theorem isClosed_trivialInvertibleFibreLocus_of_flat_projective
    [IsNoetherianRing R] [X.IsProjectiveOver R] [Flat (X ↘ Spec (CommRingCat.of R))]
    [GeometricallyIntegral (X ↘ Spec (CommRingCat.of R))]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (L : InvertibleSheaf X) :
    IsClosed (trivialInvertibleFibreLocus (R := R) L) :=
  isClosed_trivialInvertibleFibreLocus L (flat_invertibleStalk L) (flat_invertibleStalk L.dual)
    (fun n => Scheme.Modules.finite_cohomology_of_isProjectiveOver R L.obj n)
    (fun n => Scheme.Modules.finite_cohomology_of_isProjectiveOver R L.dual.obj n)

end Relative

end
end GonalityDensity

#print axioms GonalityDensity.lineBundleClass_eq_one_of_nontrivial_cohomology_dual
#print axioms GonalityDensity.lineBundleClass_eq_one_iff_finrank_cohomology_dual
#print axioms GonalityDensity.isClosed_trivialInvertibleFibreLocus
#print axioms GonalityDensity.isClosed_trivialInvertibleFibreLocus_of_flat_projective
