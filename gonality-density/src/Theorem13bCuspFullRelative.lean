import Theorem13bCuspFullSmooth
import Theorem13bCuspSmoothCriterion
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank

/-! The arithmetic full-level compactification is a smooth relative curve at good primes. -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "X" => compactFull N p hg hl
private abbrev fullOpenScheme := (goodPrimeFamily N p hg hl).base
local notation "Y" => fullOpenScheme N p hg hl
local notation "f" => compactFullStructure N p hg hl

/-- Smoothness over the DVR follows from properness, flatness, and the smooth special fibre. -/
theorem compactFull_smooth : Smooth f := by
  let t := (fullProjectiveJ N p hg hl).fromNormalization
  let s := projectiveLine R ↘ Spec (.of R)
  have ht := compactFull_finite N p hg hl
  have hs : Smooth s := inferInstanceAs (Smooth (projectiveLine R ↘ Spec (.of R)))
  have ht' : LocallyOfFiniteType t := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType t).mp ht).2
  have hs' : LocallyOfFiniteType s := inferInstance
  have hf : LocallyOfFiniteType f := MorphismProperty.comp_mem @LocallyOfFiniteType t s ht' hs'
  have : LocallyOfFinitePresentation f :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType («f» := f)).mpr hf
  have := compactFull_proper N p hg hl
  have := compactFull_flat N p hg hl
  have := compactFull_special_smooth N p hg hl
  exact smooth_of_residueField_pullback f

/-- The arithmetic full-level compactification is smooth of relative dimension one,
as seen by extending the rank of the relative differentials from the dense modular open. -/
theorem compactFull_smoothOfRelativeDimension : SmoothOfRelativeDimension 1 f := by
  let j := fullProjectiveJ N p hg hl
  let i := j.toNormalization
  let S := Spec (.of R)
  have : IsOpenImmersion i := compactFull_openImmersion N p hg hl
  have : IsSchemeTheoreticallyDominant i :=
    inferInstanceAs (IsSchemeTheoreticallyDominant j.toNormalization)
  have hd : DenseRange i := i.denseRange
  let _ : Scheme.Over X S := ⟨f⟩
  let _ : Scheme.Over Y S := ⟨i ≫ f⟩
  have : i.IsOver S := ⟨rfl⟩
  have : Smooth (X ↘ S) := compactFull_smooth N p hg hl
  have hY : SmoothOfRelativeDimension 1 (Y ↘ S) := by
    change SmoothOfRelativeDimension 1 (j.toNormalization ≫ compactFullStructure N p hg hl)
    rw [compactFull_open_over N p hg hl]
    exact goodPrimeFamily_smooth N p hg hl
  have : Smooth (Y ↘ S) := SmoothOfRelativeDimension.smooth 1 _
  let E := FiniteLocallyFreeSheaf.relativeDifferentials R X
  let Z := E.rankLocus 1
  have hZ : Set.range i ⊆ (Z : Set X) := by
    rintro _ ⟨u, rfl⟩
    apply FiniteLocallyFreeSheaf.mem_rankLocus.mpr
    rw [← FiniteLocallyFreeSheaf.rank_relativeDifferentials_of_isOpenImmersion R i u]
    exact FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R 1 u
  have hc := Z.isClosed.closure_subset_iff.mpr hZ
  rw [hd.closure_eq] at hc
  exact smoothOfRelativeDimension_of_forall_rank_relativeDifferentials_eq R
    (fun x ↦ FiniteLocallyFreeSheaf.mem_rankLocus.mp (hc (Set.mem_univ x)))

#print axioms compactFull_smooth
#print axioms compactFull_smoothOfRelativeDimension

end
end Theorem13
