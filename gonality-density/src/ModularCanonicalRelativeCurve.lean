import ModularCanonicalArithmeticSmooth
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank

/-!
# Pure relative dimension of the canonical modular family
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]

/-- The smooth proper canonical modular family has relative dimension one. The rank
of its relative differentials is locally constant and equals one on the dense fine open. -/
theorem modularNormalizationStructure_smoothOfRelativeDimension
    (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    SmoothOfRelativeDimension 1 (modularNormalizationStructure N) := by
  let R := PrimeToLevelRing N
  let X := normalizedModularJLine N
  let U := commonYOne N
  let i := modularToJLineNormalization N
  let _ : X.Over (Spec (.of R)) := ⟨modularNormalizationStructure N⟩
  let _ : U.Over (Spec (.of R)) := ⟨levelStructure N (levelInvertBase N)⟩
  have : IsOpenImmersion i := modularToJLineNormalization_isOpenImmersion N hN
  have : i.IsOver (Spec (.of R)) := ⟨modularToJLineNormalization_comp N⟩
  have : Smooth (X ↘ Spec (.of R)) := (modularNormalizationStructure_smooth_proper N hN hEven).1
  have hU : SmoothOfRelativeDimension 1 (U ↘ Spec (.of R)) :=
    smoothOfRelativeDimension_one_levelInvertBase N hN
  have : Smooth (U ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth 1 _
  let E := FiniteLocallyFreeSheaf.relativeDifferentials R X
  let Z := E.rankLocus 1
  have hZ : Set.range i ⊆ (Z : Set X) := by
    rintro _ ⟨u, rfl⟩
    apply FiniteLocallyFreeSheaf.mem_rankLocus.mpr
    rw [← FiniteLocallyFreeSheaf.rank_relativeDifferentials_of_isOpenImmersion R i u]
    exact FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R 1 u
  have hi : IsDominant i := inferInstanceAs (IsDominant (modularToJLineNormalization N))
  have hd := Z.isClosed.closure_subset_iff.mpr hZ
  rw [i.denseRange.closure_eq] at hd
  exact smoothOfRelativeDimension_of_forall_rank_relativeDifferentials_eq R
    (fun x ↦ FiniteLocallyFreeSheaf.mem_rankLocus.mp (hd (Set.mem_univ x)))

/-- The canonical model over a field is a smooth proper curve of pure dimension one. -/
theorem modularJLineFiberStructure_smoothOfRelativeDimension
    (hN : 4 ≤ N) (hEven : 2 ∣ N) (K : Type) [Field K] (hK : (N : K) ≠ 0) :
    SmoothOfRelativeDimension 1 (modularJLineFiberStructure N K hK) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _)
    (modularNormalizationStructure_smoothOfRelativeDimension N hN hEven)

#print axioms modularNormalizationStructure_smoothOfRelativeDimension
#print axioms modularJLineFiberStructure_smoothOfRelativeDimension

end
end NajmanSupersingular.YOneModel
