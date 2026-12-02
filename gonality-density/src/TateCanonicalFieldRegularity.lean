import TateCanonicalInfinityRegularity

/-!
# The canonical Tate charts over algebraically closed coefficient fields
-/

open AlgebraicGeometry CategoryTheory Limits Polynomial
open TauCeti TauCeti.AlgebraicGeometry
open scoped PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

variable (N : ℕ) [NeZero N]
variable (k : Type) [Field k] [Algebra (PrimeToLevelRing N) k]

local notation "B" => PrimeToLevelRing N
local notation "C" => cyclotomicTateCoefficients N

/-- Over every algebraically closed field of characteristic prime to the level, the
actual canonical formal ring has tame charts. The cyclotomic coefficient ring is
localized at the kernel of the chosen specialization, and its charts base change to
the specified field. -/
theorem tateCanonicalFormalRing_algClosed_has_tameCharts_of_signComparison [IsAlgClosed k]
    (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) :
    let _ := tateCanonicalFormalBaseAlgebra N k
    IsFiniteProductOfStandardTameCovers k⟦X⟧ (TateCanonicalFormalRing N k)
      (PowerSeries.X : k⟦X⟧) := by
  let _ := tateCanonicalFormalBaseAlgebra N k
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (cyclotomic N k)
    (degree_cyclotomic_pos N k (NeZero.pos N)).ne'
  have hx' : (cyclotomic N B).eval₂ (algebraMap B k) x = 0 := by
    rw [← Polynomial.eval_map, map_cyclotomic]
    exact hx
  let f : C →+* k := AdjoinRoot.lift (algebraMap B k) x hx'
  let p := RingHom.ker f
  have : p.IsPrime := RingHom.ker_isPrime f
  let R := Localization.AtPrime p
  let _ : Algebra B R := tateCoefficientLocalizationAlgebra N C p.primeCompl
  let g : R →+* k := IsLocalization.lift (M := p.primeCompl) (g := f) fun y ↦
    isUnit_iff_ne_zero.mpr (fun hy ↦ y.property (RingHom.mem_ker.mpr hy))
  let _ : Algebra R k := g.toAlgebra
  let _ : SMul B R := (inferInstance : Algebra B R).toSMul
  let _ : SMul R k := (inferInstance : Algebra R k).toSMul
  have : IsScalarTower B R k := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
    exact Subsingleton.elim _ _
  let _ : Algebra R⟦X⟧ k⟦X⟧ := tateCoefficientPowerSeriesAlgebra R k
  let _ : Algebra R⟦X⟧ (TateCanonicalFormalRing N R) := tateCanonicalFormalBaseAlgebra N R
  obtain ⟨e⟩ := tateCanonicalFormalRing_equiv_coefficientTensor N R k hN
  have h :=
    (tateCanonicalFormalRing_cyclotomicLocalization_has_tameCharts_of_signComparison N p hN hSign).baseChange k⟦X⟧
  change IsFiniteProductOfStandardTameCovers k⟦X⟧ _
    (PowerSeries.map (algebraMap R k) PowerSeries.X) at h
  rw [PowerSeries.map_X] at h
  exact h.of_algEquiv e.symm

/-- The even-level form of the punctured sign comparison result. -/
theorem tateCanonicalFormalRing_algClosed_has_tameCharts [IsAlgClosed k]
    (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    let _ := tateCanonicalFormalBaseAlgebra N k
    IsFiniteProductOfStandardTameCovers k⟦X⟧ (TateCanonicalFormalRing N k)
      (PowerSeries.X : k⟦X⟧) :=
  tateCanonicalFormalRing_algClosed_has_tameCharts_of_signComparison N k hN (hasPuncturedSignComparison_of_even_level N hEven)

/-- The canonical j-line model over any field has regular local rings above infinity
when the level is inverted in the field and the punctured sign comparison holds. -/
theorem canonicalJLine_regular_stalk_of_infinity_tame_of_signComparison
    (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) (y : canonicalJLineModelOverField N k)
    (hy : (canonicalJLineMapOverField N k) y ∈ Set.range (projectiveLine.infinitySection k)) :
    IsRegularLocalRing ((canonicalJLineModelOverField N k).presheaf.stalk y) := by
  let L := AlgebraicClosure k
  let _ : Algebra B L := ((algebraMap k L).comp (algebraMap B k)).toAlgebra
  let _ : SMul B L := (inferInstance : Algebra B L).toSMul
  have : IsScalarTower B k L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra L⟦X⟧ (TateCanonicalFormalRing N L) := tateCanonicalFormalBaseAlgebra N L
  have h := tateCanonicalFormalRing_algClosed_has_tameCharts_of_signComparison N L hN hSign
  have hReg := isRegularRing_of_finiteProductTameCuspCharts L (TateCanonicalFormalRing N L) h
  exact canonicalJLine_regular_stalk_of_infinity_after_fieldExtension N k L hN hReg y hy

/-- The even-level form of the punctured sign comparison result. -/
theorem canonicalJLine_regular_stalk_of_infinity_tame
    (hN : 4 ≤ N) (hEven : 2 ∣ N) (y : canonicalJLineModelOverField N k)
    (hy : (canonicalJLineMapOverField N k) y ∈ Set.range (projectiveLine.infinitySection k)) :
    IsRegularLocalRing ((canonicalJLineModelOverField N k).presheaf.stalk y) :=
  canonicalJLine_regular_stalk_of_infinity_tame_of_signComparison N k hN (hasPuncturedSignComparison_of_even_level N hEven)
    y hy

#print axioms tateCanonicalFormalRing_algClosed_has_tameCharts
#print axioms tateCanonicalFormalRing_algClosed_has_tameCharts_of_signComparison
#print axioms canonicalJLine_regular_stalk_of_infinity_tame
#print axioms canonicalJLine_regular_stalk_of_infinity_tame_of_signComparison

end
end NajmanSupersingular.YOneModel
