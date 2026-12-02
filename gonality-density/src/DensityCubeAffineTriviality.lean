import DensityCubeGrauertSections
import DensityCubeGluing
import DensityCubeSectionNeighbourhood
import DensityTranslationIntersection
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral

/-! # Closed and open trivial-fibre loci give the affine see-saw conclusion -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Residue

variable {R : Type u} [CommRing R] (p : PrimeSpectrum R)

private theorem specResidueMap_apply (x : Spec (.of p.asIdeal.ResidueField)) :
    (Spec.algebraMap R p.asIdeal.ResidueField) x = p := by
  change (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) x = p
  rw [Spec.map_apply]
  refine PrimeSpectrum.ext ?_
  have hx : x.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ x.asIdeal x.isPrime
  change Ideal.comap (algebraMap R p.asIdeal.ResidueField) x.asIdeal = p.asIdeal
  rw [hx, ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]

theorem range_specResidueMap :
    Set.range (Spec.algebraMap R p.asIdeal.ResidueField) = ({p} : Set (Spec (.of R))) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro q ⟨x, rfl⟩
    exact Set.mem_singleton_iff.mpr (specResidueMap_apply p x)
  · rintro q hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    exact ⟨IsLocalRing.closedPoint p.asIdeal.ResidueField, specResidueMap_apply p _⟩

end Residue

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsReduced R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    [Flat (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]
    [IsAffineHom (pullback.diagonal (terminal.from X))]

local notation "Base" => Spec (CommRingCat.of R)
local notation "q" => X ↘ Base
local notation "κ" p => (PrimeSpectrum.asIdeal p).ResidueField
local notation "b" p => Spec.algebraMap R (κ p)
local notation "fibreProjection" p => pullback.fst (q) (b p)
local notation "v" p => pullback.snd (q) (b p)

omit [IsNoetherianRing R] [IsReduced R] [Flat (X ↘ Spec (.of R))]
    [IsAffineHom (pullback.diagonal (terminal.from X))] in
theorem finrank_cohomology_zero_of_trivialFibre (M : InvertibleSheaf X)
    (p : PrimeSpectrum R) (hTriv : p ∈ trivialInvertibleFibreLocus (R := R) M) :
    letI : (pullback (q) (b p)).Over (Spec (.of (κ p))) := ⟨v p⟩
    Module.finrank (κ p) (Cohomology ((Scheme.Modules.pullback (fibreProjection p)).obj M.obj) 0) = 1 := by
  let Y := pullback (q) (b p)
  let : Y.Over (Spec (.of (κ p))) := ⟨v p⟩
  have hp : IsProper (Y ↘ Spec (.of (κ p))) := inferInstanceAs (IsProper (v p))
  have hg : GeometricallyIntegral (Y ↘ Spec (.of (κ p))) := inferInstanceAs (GeometricallyIntegral (v p))
  let L := (InvertibleSheaf.pullback (fibreProjection p)).obj M
  have ht : LineBundleClass.mk L = 1 := hTriv
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp ht
  let e' := e ≪≫ (InvertibleSheaf.trivialObjIsoUnit Y).symm
  have h := (cohomologyBaseLinearEquivOfIso (κ p) e' 0).finrank_eq
  exact h.trans (finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral (κ p))

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
set_option maxHeartbeats 1900000 in
/-- If a line bundle on an affine reduced projective family is trivial on every fibre, it is
trivial locally over the base. This recovers actual open trivializations by Grauert's theorem. -/
theorem exists_localTrivialization_of_all_trivialFibres (M : InvertibleSheaf X)
    (hAll : ∀ p : PrimeSpectrum R, p ∈ trivialInvertibleFibreLocus (R := R) M)
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hCover : ⨆ i, U i = ⊤)
    (p : PrimeSpectrum R) :
    ∃ V : (Base).Opens, p ∈ V ∧
      Nonempty ((Scheme.Modules.pullback ((q) ⁻¹ᵁ V).ι).obj M.obj ≅
        𝟙_ (((q) ⁻¹ᵁ V : X.Opens) : Scheme).Modules) := by
  obtain ⟨s, hs⟩ := exists_nonzero_actual_fibreSection_of_constant_cohomology_zero U M.obj hU hCover
    (invertibleSheaf_flat_baseStalk M)
    (fun n ↦ Scheme.Modules.finite_cohomology_of_isProjectiveOver R M.obj n) 1 (by decide)
    (fun p ↦ finrank_cohomology_zero_of_trivialFibre M p (hAll p)) p
  have hRng : Set.range (fibreProjection p) = (q) ⁻¹' {p} := by
    rw [Scheme.Pullback.range_fst, range_specResidueMap p]
  have hGI : GeometricallyIntegral (v p) := inferInstance
  have hInt : IsIntegral (pullback (q) (b p)) := GeometricallyIntegral.isIntegral_of_subsingleton (v p)
  let L := (InvertibleSheaf.pullback (fibreProjection p)).obj M
  have ht : LineBundleClass.mk L = 1 := hAll p
  exact exists_open_trivialization_of_nonzero_section_on_fibre (q) p (fibreProjection p) (v p) hRng M ht s hs

set_option maxHeartbeats 1800000 in
/-- Over a connected reduced Noetherian affine base the see-saw closedness result upgrades
openness of the trivial-fibre locus to an actual global trivialization on the normalized product. -/
theorem nonempty_iso_unit_product_of_open_trivialFibres
    {k : Type u} [Field k] [Algebra k R] {P : Scheme.{u}} (π : P ⟶ Spec (.of k))
    [IsProper π] [GeometricallyIntegral π] {j : X ⟶ P}
    (H : IsPullback j (q) π (Spec.algebraMap k R))
    [PreconnectedSpace (PrimeSpectrum R)] (s : (Base) ⟶ X) (hs : s ≫ (q) = 𝟙 (Base))
    (M : InvertibleSheaf X)
    (hRestrict : Nonempty ((Scheme.Modules.pullback s).obj M.obj ≅ 𝟙_ ((Base).Modules)))
    (hOpen : IsOpen (trivialInvertibleFibreLocus (R := R) M))
    (p₀ : PrimeSpectrum R) (hp₀ : p₀ ∈ trivialInvertibleFibreLocus (R := R) M)
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hCover : ⨆ i, U i = ⊤) :
    Nonempty (M.obj ≅ 𝟙_ X.Modules) := by
  have hClosed := isClosed_trivialInvertibleFibreLocus_of_flat_projective (R := R) M
  have hClopen : IsClopen (trivialInvertibleFibreLocus (R := R) M) := ⟨hClosed, hOpen⟩
  have hTop := hClopen.eq_univ ⟨p₀, hp₀⟩
  have hAll (p : PrimeSpectrum R) : p ∈ trivialInvertibleFibreLocus (R := R) M := by
    rw [hTop]
    exact Set.mem_univ _
  choose V hV hMV using exists_localTrivialization_of_all_trivialFibres M hAll U hU hCover
  have hCV : IsOpenCover V := by
    show (⨆ p, V p) = ⊤
    apply top_unique
    intro p _
    exact Opens.mem_iSup.mpr ⟨p, hV p⟩
  exact nonempty_iso_unit_of_locallyTrivialProduct π H s hs M.obj V hCV hMV hRestrict

#print axioms range_specResidueMap
#print axioms finrank_cohomology_zero_of_trivialFibre
#print axioms exists_localTrivialization_of_all_trivialFibres
#print axioms nonempty_iso_unit_product_of_open_trivialFibres

end
end GonalityDensity
