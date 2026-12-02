import DensityMordellLangIntegralNorm
import DensityMordellLangWeightedFormalNorm
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-! # Weighted vanishing for a field norm on an étale neighborhood -/

open MvPolynomial
open scoped ENNReal

namespace GonalityDensity

set_option backward.isDefEq.respectTransparency false in
/-- A single polynomial represents the field norm and preserves weighted vanishing
on any formal branch compatible with Taylor coordinates. Finite flatness of the
coordinate algebra is unnecessary. -/
theorem exists_weighted_fieldNormRepresentative {k F σ A K L : Type*}
    [Field k] [Field F] [Algebra k F]
    [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    [Field K] [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]
    [Field L] [Algebra (MvPolynomial σ k) L] [Algebra A L] [Algebra K L]
    [IsScalarTower (MvPolynomial σ k) A L] [IsScalarTower (MvPolynomial σ k) K L]
    [FiniteDimensional K L] (b : A) (hb : IsIntegral (MvPolynomial σ k) b) :
    ∃ P : MvPolynomial σ k, algebraMap (MvPolynomial σ k) K P = Algebra.norm K (algebraMap A L b) ∧
      ∀ (x : σ → F) (φ : A →ₐ[k] MvPowerSeries σ F)
        (_ : ∀ i, φ (algebraMap (MvPolynomial σ k) A (MvPolynomial.X i)) =
          MvPowerSeries.C (x i) + MvPowerSeries.X i)
        (r : σ → ℕ) (t : ℝ≥0∞),
        φ b ∈ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) t →
        t ≤ MvPolynomial.weightedIndex r x (MvPolynomial.map (algebraMap k F) P) := by
  let R := MvPolynomial σ k
  let S := MvPowerSeries σ F
  obtain ⟨P, hP, hspec⟩ := exists_fieldNormRepresentative_with_specialization
    (R := R) (K := K) (L := L) b hb
  refine ⟨P, hP, fun x φ hcoord r t ht ↦ ?_⟩
  let g := formalTaylor (K := k) x
  let : Algebra R S := g.toRingHom.toAlgebra
  have hComm := formalTaylor_eq_comp_of_coordinates x φ hcoord
  let τ : A →ₐ[R] S :=
    { toRingHom := φ.toRingHom
      commutes' p := DFunLike.congr_fun hComm p }
  obtain ⟨z, hz⟩ := hspec S τ
  change g P = φ b * z at hz
  apply le_weightedIndex_of_formalTaylor_mem_weightedJetIdeal x r
  exact hz.symm ▸ Ideal.mul_mem_right z _ ht

/-- The formal branch can be constructed on a formally étale neighborhood of the
chosen point, even if the underlying finite projection is ramified elsewhere. -/
theorem exists_etaleNeighborhood_le_weightedIndex_fieldNorm {k F σ A A' K L : Type*}
    [Field k] [Field F] [Algebra k F] [Finite σ]
    [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]
    [Field K] [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]
    [Field L] [Algebra (MvPolynomial σ k) L] [Algebra A L] [Algebra K L]
    [IsScalarTower (MvPolynomial σ k) A L] [IsScalarTower (MvPolynomial σ k) K L]
    [FiniteDimensional K L]
    [CommRing A'] [Algebra k A'] [Algebra (MvPolynomial σ k) A']
    [IsScalarTower k (MvPolynomial σ k) A'] [Algebra.FormallyEtale (MvPolynomial σ k) A']
    (j : A →ₐ[MvPolynomial σ k] A') (φ : A' →ₐ[k] F)
    (b : A) (hb : IsIntegral (MvPolynomial σ k) b) :
    ∃ P : MvPolynomial σ k, algebraMap (MvPolynomial σ k) K P = Algebra.norm K (algebraMap A L b) ∧
      ∃ τ : A →ₐ[k] MvPowerSeries σ F,
        (∀ a, MvPowerSeries.constantCoeff (τ a) = φ (j a)) ∧
        ∀ (r : σ → ℕ) (t : ℝ≥0∞),
          τ b ∈ weightedJetIdeal (fun i ↦ (r i : ℝ≥0∞)⁻¹) t →
          t ≤ MvPolynomial.weightedIndex r
            (fun i ↦ φ (algebraMap (MvPolynomial σ k) A' (MvPolynomial.X i)))
            (MvPolynomial.map (algebraMap k F) P) := by
  obtain ⟨P, hP, hspec⟩ := exists_weighted_fieldNormRepresentative
    (F := F) (K := K) (L := L) b hb
  obtain ⟨τ', hτ', hcoord'⟩ := exists_etaleFormalExpansion (σ := σ) φ
  let τ := τ'.comp (j.restrictScalars k)
  refine ⟨P, hP, τ, fun a ↦ hτ' (j a), fun r t ht ↦ ?_⟩
  refine hspec _ τ (fun i ↦ ?_) r t ht
  change τ' (j (algebraMap (MvPolynomial σ k) A (MvPolynomial.X i))) = _
  rw [j.commutes]
  exact hcoord' i

end GonalityDensity

#print axioms GonalityDensity.exists_weighted_fieldNormRepresentative
#print axioms GonalityDensity.exists_etaleNeighborhood_le_weightedIndex_fieldNorm
