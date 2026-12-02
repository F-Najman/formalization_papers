import DensityMordellLangCoordinateFibreLength
import DensityMordellLangDeformedIsolatedBounds

/-! # Affine arithmetic elimination with the multiplicity before projection -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues
open scoped Nat

/-- At the expected height, no equation of a system minimal at the
chosen point can vanish identically. -/
theorem cuts_ne_zero_of_expected_height {R ι : Type*} [CommRing R] [IsNoetherianRing R]
    [Fintype ι] (f : ι → R) (p : Ideal R)
    (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (hd : p.height = Fintype.card ι) (i : ι) : f i ≠ 0 := by
  classical
  intro hi
  let T := univ.erase i
  have he : Ideal.span (Set.range f) = Ideal.span (↑(T.image f) : Set R) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases hj : j = i
      · rw [hj,hi]
        exact Ideal.zero_mem _
      · exact Ideal.subset_span (mem_image.mpr ⟨j, by simp [T,hj], rfl⟩)
    · apply Ideal.span_mono
      intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact Set.mem_range_self _
  rw [he] at hp
  have hc := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp
  rw [hd] at hc
  have h := (show Fintype.card ι ≤ (T.image f).card by exact_mod_cast hc).trans Finset.card_image_le
  have hcard : T.card < Fintype.card ι := by
    simpa [T] using Finset.card_erase_lt_of_mem (Finset.mem_univ i)
  exact hcard.not_ge h

variable {k : Type*} [Field k] [NumberField k] {r s : ℕ}

local notation "Orig" => MvPolynomial (Fin s ⊕ Fin r) k
local notation "K₀" => FractionRing (MvPolynomial (Fin r) k)
local notation "Fibre" => MvPolynomial (Fin s) (FractionRing (MvPolynomial (Fin r) k))

/-- The selected residue factor divides an eliminant bounded using only
the original equations, with exponent given by their original local
intersection length. Only the chosen component has to be generically finite. -/
theorem isolated_projection_from_original_cuts (f : Fin s → Orig)
    (p : Ideal Orig) [p.IsPrime] (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (hd : p.height = s) (hi : AlgebraicIndependent k (residueCoordinates p ∘ Sum.inr))
    (v : Fin s) (d : Fin s → ℕ)
    (he : ∀ i, (parameterFibreEquation (K := K₀) (f i)).totalDegree ≤ d i)
    (h : ℝ) (m : ℕ)
    (hH : ∀ i, (f i).logHeight ≤ h) (hm : ∀ i, (f i).support.card ≤ m)
    (W : (Fin (r+1) → ℕ) → ℕ)
    (hW : ∀ i w, (f i).weightedTotalDegree (Sum.elim (0 : Fin s → ℕ) (w ∘ Fin.succ)) ≤ W w) :
    let I := Ideal.span (Set.range f)
    let Io := Ideal.span (Set.range (fun i ↦ parameterFibreEquation (K := K₀) (f i)))
    let fibreMap := coordinateFibreHom (k := k) (σ := Fin s) (r := r)
    let q := p.map fibreMap
    let N := ∑ i, (d i - 1)
    let C₁ := s.multichoose (N+1)
    let C₀ := (s+N).choose N
    ∃ hq : q.IsMaximal, letI := hq
      let B := localCutQuotient q Io
      letI : CommRing B := inferInstanceAs (CommRing (localCutQuotient q Io))
      letI : Algebra K₀ B := inferInstanceAs (Algebra K₀ (localCutQuotient q Io))
      let z : B := algebraMap Fibre B (X v)
      ∃ (hfin : Module.Finite K₀ B) (hloc : IsLocalRing B), letI := hfin; letI := hloc
        ∃ D : MvPolynomial (Fin (r+1)) k, D ≠ 0 ∧
          (Algebra.lsmul K₀ K₀ (IsLocalRing.ResidueField B) z).charpoly ^
            (localCutIntersectionLength I p).toNat ∣ (Algebra.lmul K₀ B z).charpoly ∧
          (Algebra.lmul K₀ B z).charpoly ∣ normVariableMap (K := K₀) D ∧
          (∀ w, D.weightedTotalDegree w ≤ C₁ * W w + C₀ * w 0) ∧
          D.logHeight ≤ C₁ * (h + totalWeight k * (Real.log 3 + Real.log (2*m+1))) +
            C₀ * totalWeight k * Real.log 2 := by
  classical
  intro I Io fibreMap q N C₁ C₀
  have hdis := coordinateParameterSet_disjoint_of_independent p hi
  obtain ⟨hq,hmin,hlen⟩ := coordinateFibre_isolated_with_original_length I p hp
    (by simpa only [Nat.card_fin] using hd) hdis
  have hIo : I.map fibreMap = Io := by
    change (Ideal.span (Set.range f)).map fibreMap = _
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hIo] at hmin hlen
  have hnon := cuts_ne_zero_of_expected_height f p hp (by simpa using hd)
  obtain ⟨hFin,hLocal,D,hD,hχ,hres,hdeg,hheight⟩ :=
    exists_deformed_criticalMinor_isolated_special_bounds f v d he hnon h m hH hm W hW q hmin
  let B := localCutQuotient q Io
  have hlen' : localCutIntersectionLength I p = Module.length B B := by
    apply hlen.trans
    exact Module.length_eq_of_surjective (M := B) (Ideal.Quotient.mk_surjective (I := Io.map (algebraMap Fibre (Localization.AtPrime q))))
  refine ⟨hq,hFin,hLocal,D,hD,?_,hχ,hdeg,hheight⟩
  rw [hlen']
  exact hres

end GonalityDensity

#print axioms GonalityDensity.isolated_projection_from_original_cuts
