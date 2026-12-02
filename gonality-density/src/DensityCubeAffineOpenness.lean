import DensityCubeAffineTriviality
import DensityCubeHomologyComparisons
import DensityCubeConeBiprod

/-! # Openness of the actual trivial-fibre locus from degree-zero and degree-one tests -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory ComplexShape
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X Y₁ Y₂ : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y₁.Over (Spec (.of R))] [Y₂.Over (Spec (.of R))]
    [X.IsProjectiveOver R] [Y₁.IsProjectiveOver R] [Y₂.IsProjectiveOver R]
    [Flat (X ↘ Spec (.of R))] [Flat (Y₁ ↘ Spec (.of R))] [Flat (Y₂ ↘ Spec (.of R))]
    [GeometricallyIntegral (X ↘ Spec (.of R))]
    [GeometricallyIntegral (Y₁ ↘ Spec (.of R))] [GeometricallyIntegral (Y₂ ↘ Spec (.of R))]
    (j₁ : Y₁ ⟶ X) (hj₁ : j₁ ≫ (X ↘ Spec (.of R)) = Y₁ ↘ Spec (.of R))
    (j₂ : Y₂ ⟶ X) (hj₂ : j₂ ≫ (X ↘ Spec (.of R)) = Y₂ ↘ Spec (.of R))
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hCover : ⨆ i, U i = ⊤)
    (hU₁ : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf (fun i ↦ j₁ ⁻¹ᵁ U i)))
    (hU₂ : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf (fun i ↦ j₂ ⁻¹ᵁ U i)))

local notation "κ" p => (PrimeSpectrum.asIdeal p).ResidueField
local notation "fibre" p => Spec.algebraMap R (κ p)
local notation "proj" Q => (Q ↘ Spec (.of R))
local notation "PB" j => Scheme.Modules.pullback j
local notation "PBL[" j "," L "]" => (InvertibleSheaf.pullback j).obj L
local notation "F" p => ModuleCat.extendScalars (algebraMap R (κ p))
local notation "FN" p => (F p).mapHomologicalComplex (up ℕ)
local notation "FZ" p => (F p).mapHomologicalComplex (up ℤ)
local notation "CD[" p "," N "]" => Module.finrank (κ p)
  (Cohomology ((PB (pullback.fst (proj X) (fibre p))).obj N) 0)

private def cohomologyFibreOrderedCechLinearEquiv
    {A : Scheme.{u}} [A.Over (Spec (.of R))]
    (V : ι → A.Opens) (hV : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf V))
    (hCv : ⨆ i, V i = ⊤) (L : InvertibleSheaf A) (p : PrimeSpectrum R) :
    (((FZ p).obj (orderedCechComplex R V L.obj)).homology 0) ≃ₗ[κ p]
      Cohomology ((PB (pullback.fst (proj A) (fibre p))).obj L.obj) 0 := by
  let : (pullback (proj A) (fibre p)).Over (Spec (.of (κ p))) := ⟨pullback.snd _ _⟩
  let H : IsPullback (pullback.fst (proj A) (fibre p)) (pullback.snd (proj A) (fibre p))
      (proj A) (fibre p) := IsPullback.of_hasPullback _ _
  exact (nonempty_linearEquiv_homology_extendScalars_orderedCechComplex V L.obj hV hCv H 0).some

omit [IsNoetherianRing R] in
private theorem pullback_trivialInvertibleFibreLocus_of_trivial
    {A : Scheme.{u}} [A.Over (Spec (.of R))] (L : InvertibleSheaf A)
    (hL : LineBundleClass.mk L = 1) (p : PrimeSpectrum R) :
    p ∈ trivialInvertibleFibreLocus (R := R) L := by
  change LineBundleClass.mk (PBL[pullback.fst (proj A) (fibre p), L]) = 1
  rw [← LineBundleClass.pullback_mk, hL, LineBundleClass.pullback_one]

omit [IsNoetherianRing R] in
private theorem mem_trivialInvertibleFibreLocus_iff_positive_pair
    {A : Scheme.{u}} [A.Over (Spec (.of R))] [A.IsProjectiveOver R]
    [GeometricallyIntegral (A ↘ Spec (.of R))] (L : InvertibleSheaf A) (p : PrimeSpectrum R) :
    p ∈ trivialInvertibleFibreLocus (R := R) L ↔
      0 < Module.finrank (κ p) (Cohomology ((PB (pullback.fst (proj A) (fibre p))).obj L.obj) 0) ∧
      0 < Module.finrank (κ p) (Cohomology ((PB (pullback.fst (proj A) (fibre p))).obj L.dual.obj) 0) := by
  let Y := pullback (proj A) (fibre p)
  let g : Y ⟶ A := pullback.fst _ _
  let y : Y ⟶ Spec (.of (κ p)) := pullback.snd _ _
  let : Y.Over (Spec (.of (κ p))) := ⟨y⟩
  have : IsProper (Y ↘ Spec (.of (κ p))) :=
    inferInstanceAs (IsProper (pullback.snd (proj A) (fibre p)))
  have : GeometricallyIntegral y :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd (proj A) (fibre p)))
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton y
  let Lp := PBL[g, L]
  let Ld := PBL[g, L.dual]
  have hD : LineBundleClass.mk Lp.dual = LineBundleClass.mk Ld := by
    change LineBundleClass.mk (PBL[g, L]).dual = LineBundleClass.mk (PBL[g, L.dual])
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hD
  have hh := (cohomologyBaseLinearEquivOfIso (κ p) e 0).finrank_eq
  change LineBundleClass.mk Lp = 1 ↔
    0 < Module.finrank (κ p) (Cohomology Lp.obj 0) ∧ 0 < Module.finrank (κ p) (Cohomology Ld.obj 0)
  rw [lineBundleClass_eq_one_iff_finrank_cohomology_dual (k := κ p) Lp, hh]

local notation "PairInjective[" M "," p "," n "]" => Mono (HomologicalComplex.homologyMap (biprod.lift
    ((FN p).map (fullCubeCechPullback j₁ hj₁ (M).obj U))
    ((FN p).map (fullCubeCechPullback j₂ hj₂ (M).obj U))) n)

include hU hCover hU₁ hU₂ in
set_option maxHeartbeats 4200000 in
private theorem exists_open_positive_fibreCohomology_of_faceTests
    (M : InvertibleSheaf X)
    (h₁ : LineBundleClass.mk (PBL[j₁, M]) = 1) (h₂ : LineBundleClass.mk (PBL[j₂, M]) = 1)
    (p : PrimeSpectrum R) (hp : p ∈ trivialInvertibleFibreLocus (R := R) M)
    (hInj₀ : PairInjective[M, p, 0]) (hInj₁ : PairInjective[M, p, 1]) :
    ∃ V : Set (PrimeSpectrum R), IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V, 0 < CD[q, M.obj] := by
  let V₁ := fun i ↦ j₁ ⁻¹ᵁ U i
  let V₂ := fun i ↦ j₂ ⁻¹ᵁ U i
  have hCov₁ : ⨆ i, V₁ i = ⊤ := by rw [show (⨆ i, V₁ i) = j₁ ⁻¹ᵁ (⨆ i, U i) from
    (j₁.preimage_iSup U).symm, hCover, j₁.preimage_top]
  have hCov₂ : ⨆ i, V₂ i = ⊤ := by rw [show (⨆ i, V₂ i) = j₂ ⁻¹ᵁ (⨆ i, U i) from
    (j₂.preimage_iSup U).symm, hCover, j₂.preimage_top]
  let K := orderedCechComplex R U M.obj
  let A := orderedCechComplex R V₁ (PBL[j₁, M]).obj
  let B := orderedCechComplex R V₂ (PBL[j₂, M]).obj
  let φ : K ⟶ A ⊞ B := biprod.lift (orderedCubeCechPullback U M.obj j₁ hj₁)
    (orderedCubeCechPullback U M.obj j₂ hj₂)
  let N : ℤ := Nat.card ι - 1
  have : K.IsStrictlyLE N := isStrictlyLE_orderedCubeCech U M.obj
  have : A.IsStrictlyLE N := isStrictlyLE_orderedCubeCech V₁ (PBL[j₁, M]).obj
  have : B.IsStrictlyLE N := isStrictlyLE_orderedCubeCech V₂ (PBL[j₂, M]).obj
  have : (A ⊞ B).IsStrictlyLE N := isStrictlyLE_cochainBiprod A B N
  have : (A ⊞ B).IsStrictlyGE 0 := isStrictlyGE_cochainBiprod A B 0
  have hFlatK (i : ℤ) : Module.Flat R (K.X i) :=
    flat_orderedCubeCech_X U M.obj hU (invertibleSheaf_flat_baseStalk M) i
  have hFlatL (i : ℤ) : Module.Flat R ((A ⊞ B).X i) := by
    have : Module.Flat R (A.X i) := flat_orderedCubeCech_X V₁ (PBL[j₁, M]).obj hU₁
      (invertibleSheaf_flat_baseStalk (PBL[j₁, M])) i
    have : Module.Flat R (B.X i) := flat_orderedCubeCech_X V₂ (PBL[j₂, M]).obj hU₂
      (invertibleSheaf_flat_baseStalk (PBL[j₂, M])) i
    exact flat_cochainBiprod_X A B i
  have hFinK (i : ℤ) : Module.Finite R (K.homology i) :=
    finite_homology_orderedCubeCech U M.obj hU hCover (fun _ ↦ inferInstance) i
  have hFinL (i : ℤ) : Module.Finite R ((A ⊞ B).homology i) := by
    have : Module.Finite R (A.homology i) := finite_homology_orderedCubeCech
      V₁ (PBL[j₁, M]).obj hU₁ hCov₁ (fun _ ↦ inferInstance) i
    have : Module.Finite R (B.homology i) := finite_homology_orderedCubeCech
      V₂ (PBL[j₂, M]).obj hU₂ hCov₂ (fun _ ↦ inferInstance) i
    exact finite_homology_cochainBiprod A B i
  let ES (q : PrimeSpectrum R) := cohomologyFibreOrderedCechLinearEquiv U hU hCover M q
  have hOne : Module.finrank (κ p) (((FZ p).obj K).homology 0) = 1 :=
    (ES p).finrank_eq.trans (finrank_cohomology_zero_of_trivialFibre M p hp)
  have hTwo (q : PrimeSpectrum R) : Module.finrank (κ q) (((FZ q).obj (A ⊞ B)).homology 0) = 2 := by
    let e₁ := cohomologyFibreOrderedCechLinearEquiv V₁ hU₁ hCov₁ (PBL[j₁, M]) q
    let e₂ := cohomologyFibreOrderedCechLinearEquiv V₂ hU₂ hCov₂ (PBL[j₂, M]) q
    have d₁ : Module.finrank (κ q) (((FZ q).obj A).homology 0) = 1 := e₁.finrank_eq.trans
      (finrank_cohomology_zero_of_trivialFibre _ q (pullback_trivialInvertibleFibreLocus_of_trivial _ h₁ q))
    have d₂ : Module.finrank (κ q) (((FZ q).obj B).homology 0) = 1 := e₂.finrank_eq.trans
      (finrank_cohomology_zero_of_trivialFibre _ q (pullback_trivialInvertibleFibreLocus_of_trivial _ h₂ q))
    have : Module.Finite (κ q) (((FZ q).obj A).homology 0) :=
      Module.finite_of_finrank_pos (d₁.symm ▸ Nat.zero_lt_one)
    have : Module.Finite (κ q) (((FZ q).obj B).homology 0) :=
      Module.finite_of_finrank_pos (d₂.symm ▸ Nat.zero_lt_one)
    rw [(homologyCochainBiprodLinearEquiv A B (F q) 0).finrank_eq, Module.finrank_prod, d₁, d₂]
  have hInjO (n : ℕ) (h : PairInjective[M, p, n]) :
      Mono (HomologicalComplex.homologyMap ((FZ p).map φ) (n : ℤ)) :=
    mono_homologyMap_orderedCubeCechPair_of_full (F p) n j₁ hj₁ j₂ hj₂ U M.obj h
  obtain ⟨V, hV, hpV, hPos⟩ := exists_open_nonzero_homology_of_twoFace_test φ 0 N
    hFlatK hFlatL hFinK hFinL p hTwo hOne (hInjO 0 hInj₀) (hInjO 1 hInj₁)
  exact ⟨V, hV, hpV, fun q hq ↦ ((ES q).finrank_eq).symm ▸ hPos q hq⟩

include hU hCover hU₁ hU₂ in
set_option maxHeartbeats 3500000 in
/-- The literal trivial-fibre locus is open when the two actual faces are trivial and
restriction is jointly injective in degrees zero and one on each trivial fibre for
the line bundle and its dual. -/
theorem isOpen_trivialInvertibleFibreLocus_of_twoFaceTests
    (M : InvertibleSheaf X)
    (h₁ : LineBundleClass.mk (PBL[j₁, M]) = 1) (h₂ : LineBundleClass.mk (PBL[j₂, M]) = 1)
    (hTest : ∀ p ∈ trivialInvertibleFibreLocus (R := R) M, ∀ n : Fin 2,
      PairInjective[M, p, (n : ℕ)] ∧ PairInjective[M.dual, p, (n : ℕ)]) :
    IsOpen (trivialInvertibleFibreLocus (R := R) M) := by
  have hd (p : PrimeSpectrum R) (h : p ∈ trivialInvertibleFibreLocus (R := R) M) :
      p ∈ trivialInvertibleFibreLocus (R := R) M.dual := by
    change LineBundleClass.mk (PBL[pullback.fst (proj X) (fibre p), M.dual]) = 1
    change LineBundleClass.mk (PBL[pullback.fst (proj X) (fibre p), M]) = 1 at h
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_mk, h, inv_one]
  have hD₁ : LineBundleClass.mk (PBL[j₁, M.dual]) = 1 := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_mk, h₁, inv_one]
  have hD₂ : LineBundleClass.mk (PBL[j₂, M.dual]) = 1 := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_mk, h₂, inv_one]
  refine isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_
  obtain ⟨V, hVo, hpV, hV⟩ := exists_open_positive_fibreCohomology_of_faceTests
    j₁ hj₁ j₂ hj₂ U hU hCover hU₁ hU₂ M h₁ h₂ p hp (hTest p hp 0).1 (hTest p hp 1).1
  obtain ⟨W, hWo, hpW, hW⟩ := exists_open_positive_fibreCohomology_of_faceTests
    j₁ hj₁ j₂ hj₂ U hU hCover hU₁ hU₂ M.dual hD₁ hD₂ p (hd p hp) (hTest p hp 0).2 (hTest p hp 1).2
  exact Filter.mem_of_superset ((hVo.inter hWo).mem_nhds ⟨hpV, hpW⟩)
    (fun q hq ↦ (mem_trivialInvertibleFibreLocus_iff_positive_pair (R := R) M q).2
      ⟨hV q hq.1, hW q hq.2⟩)

#print axioms isOpen_trivialInvertibleFibreLocus_of_twoFaceTests

end
end GonalityDensity
