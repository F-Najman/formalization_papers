import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename

namespace GonalityDensity

open MvPolynomial Finset

open Classical in
/-- Embedding one block of polynomial variables preserves each coefficient
up to reindexing and gives zero degree in every other block. -/
theorem degreeOf_rename_le_block
    {k σ τ : Type*} [CommRing k] (e : σ ↪ τ) (P : MvPolynomial σ k)
    (D : ℕ) (hD : ∀ i, P.degreeOf i ≤ D) (t : τ) :
    (rename e P).degreeOf t ≤ (if t ∈ Set.range e then D else 0) := by
  classical
  by_cases h : t ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    simpa [degreeOf_rename_of_injective e.injective] using hD i
  · rw [if_neg h]
    apply degreeOf_le_iff.mpr
    intro a ha
    rw [support_rename_of_injective e.injective] at ha
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    rw [Finsupp.mapDomain_of_notMem_range _ _ h]

/-- Every nonzero coefficient after renaming comes from an original
coefficient, with its exact value. -/
theorem coeff_rename_from_source
    {k σ τ : Type*} [CommRing k] (e : σ ↪ τ) (P : MvPolynomial σ k) (t : τ →₀ ℕ) :
    (rename e P).coeff t = 0 ∨ ∃ u, (rename e P).coeff t = P.coeff u := by
  by_cases h : (rename e P).coeff t = 0
  · exact Or.inl h
  · obtain ⟨u,rfl,_⟩ := coeff_rename_ne_zero e P t h
    exact Or.inr ⟨u,coeff_rename_mapDomain _ e.injective _ _⟩

/-- Lifts commute with passage to any image algebra when the coefficient
maps are compatible. In particular nilpotent or unrelated components of
the original cutting scheme may be removed by taking a residue field. -/
theorem multiplication_lift_map_of_compatible_scalars
    {k K L A B I σ : Type*} [Field K] [Field L] [CommRing k] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra L B] [Fintype I]
    (f : k →+* K) (f' : k →+* L) (g : A →+* B)
    (hcompat : ∀ c : k, g (algebraMap K A (f c)) = algebraMap L B (f' c))
    (u : I → A) (x : σ → A) (δ : k) (T : σ → I → I → k)
    (hT : ∀ l j, f δ • (x l * u j) = ∑ i, f (T l i j) • u i) :
    ∀ l j, f' δ • (g (x l) * g (u j)) = ∑ i, f' (T l i j) • g (u i) := by
  intro l j
  have hh := congrArg g (hT l j)
  simpa only [Algebra.smul_def,map_mul,map_sum,hcompat] using hh

end GonalityDensity

#print axioms GonalityDensity.degreeOf_rename_le_block
#print axioms GonalityDensity.coeff_rename_from_source
#print axioms GonalityDensity.multiplication_lift_map_of_compatible_scalars
